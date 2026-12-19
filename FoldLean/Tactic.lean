import Lean.Elab.Tactic
import Lean.Data.Json
import FoldLean.Core
import FoldLean.Q
import FoldLean.Proofs
import FoldLean.Bridge
import FoldLean.BitVec
import FoldLean.BitVecProofs
import FoldLean.Det
import FoldLean.DetProofs
import FoldLean.DetPoly
import FoldLean.DetPolyProofs

namespace FoldLean.Tactic

open Lean Meta Elab Tactic

/-- Affine vector `[c, n_1, ..., n_r]` represented as exact `(num, den)` pairs (`den > 0`). -/
abbrev AffVec := Array (Int × Nat)

private def ratGcd (a b : Nat) : Nat := Nat.gcd a b

private def normPair (p : Int) (q : Nat) : Int × Nat :=
  let q' := if q == 0 then 1 else q
  let g := Nat.gcd p.natAbs q'
  (p / (g : Int), q' / g)

private def addPair (a b : Int × Nat) : Int × Nat :=
  normPair (a.1 * (b.2 : Int) + b.1 * (a.2 : Int)) (a.2 * b.2)

private def mulPair (a b : Int × Nat) : Int × Nat :=
  normPair (a.1 * b.1) (a.2 * b.2)

private def addVec (v1 v2 : AffVec) : AffVec :=
  Array.zipWith addPair v1 v2

private def scaleVec (s : Int × Nat) (v : AffVec) : AffVec :=
  v.map (mulPair s ·)

private partial def parseRatScalar? (e : Expr) : MetaM (Option (Int × Nat)) := do
  let e ← instantiateMVars e
  if let some n := e.rawNatLit? then
    return some ((n : Int), 1)
  match_expr e with
  | OfNat.ofNat _ n _ =>
    if let some nv := n.rawNatLit? then
      return some ((nv : Int), 1)
    return none
  | Neg.neg _ _ a =>
    let some p ← parseRatScalar? a | return none
    return some (-p.1, p.2)
  | HDiv.hDiv _ _ _ _ a b =>
    let some pa ← parseRatScalar? a | return none
    let some pb ← parseRatScalar? b | return none
    if pb.1 == 0 then return none
    let num := if pb.1 > 0 then pa.1 * (pb.2 : Int) else -(pa.1 * (pb.2 : Int))
    return some (normPair num (pa.2 * pb.1.natAbs))
  | _ => return none

private partial def parseAffine? (vars : Array FVarId) (e : Expr) : MetaM (Option AffVec) := do
  let len := vars.size + 1
  let zeroVec : AffVec := Array.replicate len (0, 1)
  let e ← instantiateMVars e
  if let some sc ← parseRatScalar? e then
    return some (zeroVec.set! 0 sc)
  if e.isFVar then
    let fv := e.fvarId!
    if let some idx := vars.findIdx? (· == fv) then
      return some (zeroVec.set! (idx + 1) (1, 1))
    return none
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b =>
    let some va ← parseAffine? vars a | return none
    let some vb ← parseAffine? vars b | return none
    return some (addVec va vb)
  | HSub.hSub _ _ _ _ a b =>
    let some va ← parseAffine? vars a | return none
    let some vb ← parseAffine? vars b | return none
    return some (addVec va (scaleVec (-1, 1) vb))
  | Neg.neg _ _ a =>
    let some va ← parseAffine? vars a | return none
    return some (scaleVec (-1, 1) va)
  | HMul.hMul _ _ _ _ a b =>
    if let some sa ← parseRatScalar? a then
      let some vb ← parseAffine? vars b | return none
      return some (scaleVec sa vb)
    if let some sb ← parseRatScalar? b then
      let some va ← parseAffine? vars a | return none
      return some (scaleVec sb va)
    return none
  | _ => return none

/-- Extract `(factorExpr, power)` pairs from a product expression `F₁ * F₂ ^ p * ...`. -/
private partial def collectProdFactors (e : Expr) : MetaM (Array (Expr × Nat)) := do
  let e ← instantiateMVars e
  match_expr e with
  | HMul.hMul _ _ _ _ a b =>
    let fa ← collectProdFactors a
    let fb ← collectProdFactors b
    return fa ++ fb
  | HPow.hPow _ _ _ _ a n =>
    if let some nv := n.rawNatLit? then
      return #[(a, nv)]
    match_expr n with
    | OfNat.ofNat _ nlit _ =>
      if let some nv := nlit.rawNatLit? then
        return #[(a, nv)]
      return #[(e, 1)]
    | _ => return #[(e, 1)]
  | _ => return #[(e, 1)]

/-- Parse LHS `1 / (F₁ * ...)` or `(F₁ * ...)⁻¹` into `(factorExpr, vec, power)` list. -/
private def parseLhsDenom (vars : Array FVarId) (lhs : Expr) :
    MetaM (Option (Array (Expr × AffVec × Nat))) := do
  let lhs ← instantiateMVars lhs
  let denomOpt? ← match_expr lhs with
    | HDiv.hDiv _ _ _ _ num den =>
      let some sc ← parseRatScalar? num | pure none
      if sc == (1, 1) then pure (some den) else pure none
    | Inv.inv _ _ den => pure (some den)
    | _ => pure none
  let some den := denomOpt? | return none
  let rawFactors ← collectProdFactors den
  let mut out := #[]
  for (f, pw) in rawFactors do
    if pw == 0 then continue
    let some vec ← parseAffine? vars f | return none
    out := out.push (f, vec, pw)
  return some out

private def qType : Expr :=
  mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Int) (mkConst ``Nat)

private def mkPairExpr (a b : Expr) (tyA tyB : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) tyA tyB a b

private def mkQExpr (num : Int) (den : Nat) : Expr :=
  let denMinus1 := if den == 0 then 0 else den - 1
  let numE : Expr := if num >= 0 then
    mkApp (mkConst ``Int.ofNat) (mkRawNatLit num.natAbs)
  else
    mkApp (mkConst ``Int.negOfNat) (mkRawNatLit num.natAbs)
  let denE := mkRawNatLit denMinus1
  mkPairExpr numE denE (mkConst ``Int) (mkConst ``Nat)

private def parseJsonPair? (j : Json) : Except String (Int × Nat) := do
  let arr ← j.getArr?
  if h : arr.size = 2 then
    let num ← arr[0].getInt?
    let den ← arr[1].getNat?
    return (num, den)
  else
    throw "Expected [num, den] pair"

private def getPythonCmd : IO String := do
  if let some p ← IO.getEnv "FOLD_PYTHON" then
    return p
  try
    let res ← IO.Process.run { cmd := "python3", args := #["--version"] }
    if res.length > 0 then return "python3"
  catch _ => pure ()
  try
    let res ← IO.Process.run { cmd := "python", args := #["--version"] }
    if res.length > 0 then return "python"
  catch _ => pure ()
  return "python"

private def getOracleScript : IO String := do
  if let some root ← IO.getEnv "FOLD_LEAN_ROOT" then
    return s!"{root}/fold_oracle.py"
  if (← System.FilePath.pathExists "fold_oracle.py") then
    return "fold_oracle.py"
  return "fold_oracle.py"

private def callFoldOracle (H : Array AffVec) (initM : Array Nat) : IO Json := do
  let hJson := Json.arr (H.map fun vec =>
    Json.arr (vec.map fun (p, q) => Json.arr #[Json.num p, Json.num (Int.ofNat q)]))
  let mJson := Json.arr (initM.map fun m => Json.num (Int.ofNat m))
  let req := Json.mkObj [("H", hJson), ("initM", mJson)]
  let pyCmd ← getPythonCmd
  let oracleScript ← getOracleScript
  let child ← IO.Process.spawn {
    cmd := pyCmd
    args := #[oracleScript]
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  child.stdin.putStr (req.compress ++ "\n")
  child.stdin.flush
  let (_, child) ← child.takeStdin
  let stdout ← child.stdout.readToEnd
  let stderr ← child.stderr.readToEnd
  let rc ← child.wait
  if rc != 0 then
    throw <| IO.userError s!"{oracleScript} failed (exit {rc}): {stderr}"
  match Json.parse stdout with
  | .ok j => return j
  | .error e => throw <| IO.userError s!"Invalid JSON from {oracleScript}: {e}\n{stdout}"

private def jsonToFoldStep (j : Json) : Except String FoldStep := do
  let kind ← (← j.getObjVal? "kind").getStr?
  match kind with
  | "keep" => return FoldStep.keep
  | "moveB" =>
    let circArr ← (← j.getObjVal? "circuit").getArr?
    let mut circ := []
    for item in circArr.toList.reverse do
      let arr ← item.getArr?
      if h : arr.size = 2 then
        let idx ← arr[0].getNat?
        let (p, q) ← parseJsonPair? arr[1]
        circ := (idx, (p, if q == 0 then 0 else q - 1)) :: circ
      else throw "Bad circuit item"
    let (dp, dq) ← parseJsonPair? (← j.getObjVal? "delta")
    return FoldStep.moveB circ (dp, if dq == 0 then 0 else dq - 1)
  | "moveC" =>
    let circArr ← (← j.getObjVal? "circuitRest").getArr?
    let mut circ := []
    for item in circArr.toList.reverse do
      let arr ← item.getArr?
      if h : arr.size = 2 then
        let idx ← arr[0].getNat?
        let (p, q) ← parseJsonPair? arr[1]
        circ := (idx, (p, if q == 0 then 0 else q - 1)) :: circ
      else throw "Bad circuitRest item"
    let jMax ← (← j.getObjVal? "jMax").getNat?
    return FoldStep.moveC circ jMax
  | other => throw s!"Unknown step kind: {other}"

private def jsonToTarget (j : Json) : Except String (List (List Nat × Q)) := do
  let arr ← j.getArr?
  let mut out := []
  for item in arr.toList.reverse do
    let pair ← item.getArr?
    if h : pair.size = 2 then
      let mArr ← pair[0].getArr?
      let m ← mArr.toList.mapM (·.getNat?)
      let (cp, cq) ← parseJsonPair? pair[1]
      out := (m, (cp, if cq == 0 then 0 else cq - 1)) :: out
    else throw "Bad target item"
  return out

private def foldStepToExpr : FoldStep → Expr
  | FoldStep.keep => mkConst ``FoldStep.keep
  | FoldStep.moveB circ delta =>
    let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) qType
    let circE := mkListLitHelper pairTy (circ.map fun (idx, (p, q)) =>
      mkPairExpr (mkRawNatLit idx) (mkQExpr p (q + 1)) (mkConst ``Nat) qType)
    mkApp2 (mkConst ``FoldStep.moveB) circE (mkQExpr delta.1 (delta.2 + 1))
  | FoldStep.moveC circRest jMax =>
    let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) qType
    let circE := mkListLitHelper pairTy (circRest.map fun (idx, (p, q)) =>
      mkPairExpr (mkRawNatLit idx) (mkQExpr p (q + 1)) (mkConst ``Nat) qType)
    mkApp2 (mkConst ``FoldStep.moveC) circE (mkRawNatLit jMax)
where
  mkListLitHelper (ty : Expr) : List Expr → Expr
    | [] => mkApp (mkConst ``List.nil [Level.zero]) ty
    | x :: xs => mkApp3 (mkConst ``List.cons [Level.zero]) ty x (mkListLitHelper ty xs)

private def mkListLit (ty : Expr) : List Expr → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) ty
  | x :: xs => mkApp3 (mkConst ``List.cons [Level.zero]) ty x (mkListLit ty xs)

private def mkNatExpr (n : Nat) : Expr :=
  mkRawNatLit n

elab "fold_pfd" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← whnfR (← goal.getType)
  let some (_, lhs, _rhs) := tgt.eq? | throwError "fold_pfd: goal must be an equality `lhs = rhs`"
  let lctx ← getLCtx
  let mut vars : Array FVarId := #[]
  for decl in lctx do
    if !decl.isImplementationDetail then
      if (← isDefEq decl.type (mkConst ``Rat)) then
        vars := vars.push decl.fvarId

  let some rawDen := ← parseLhsDenom vars lhs
    | throwError "fold_pfd: could not parse LHS as `1 / (H_1 * ... * H_k)` in Rat variables"

  let mut H : Array AffVec := #[]
  let mut H_exprs : Array Expr := #[]
  let mut initM : Array Nat := #[]
  for (fexpr, vec, pw) in rawDen do
    if let some idx := H.findIdx? (· == vec) then
      initM := initM.set! idx (initM[idx]! + pw)
    else
      H := H.push vec
      H_exprs := H_exprs.push fexpr
      initM := initM.push pw

  let certJson ← callFoldOracle H initM
  let stepsJson ← match certJson.getObjVal? "steps" >>= (·.getArr?) with
    | .ok a => pure a
    | .error e => throwError "fold_pfd: missing steps in oracle output: {e}"
  let targetJson ← match certJson.getObjVal? "target" with
    | .ok t => pure t
    | .error e => throwError "fold_pfd: missing target in oracle output: {e}"

  let steps ← match stepsJson.toList.mapM jsonToFoldStep with
    | .ok s => pure s
    | .error e => throwError "fold_pfd: bad step JSON: {e}"
  let target ← match jsonToTarget targetJson with
    | .ok t => pure t
    | .error e => throwError "fold_pfd: bad target JSON: {e}"

  let listQTy := mkApp (mkConst ``List [Level.zero]) qType
  let listNatTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let termTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) listNatTy qType

  let hExpr := mkListLit listQTy (H.toList.map fun vec =>
    mkListLit qType (vec.toList.map fun (p, q) => mkQExpr p q))
  let varsExpr := mkListLit (mkConst ``Rat) (vars.toList.map mkFVar)
  let initMExpr := mkListLit (mkConst ``Nat) (initM.toList.map mkNatExpr)
  let stepsExpr := mkListLit (mkConst ``FoldStep) (steps.map foldStepToExpr)
  let targetExpr := mkListLit termTy (target.map fun (m, (cp, cq)) =>
    mkPairExpr (mkListLit (mkConst ``Nat) (m.map mkNatExpr)) (mkQExpr cp (cq + 1)) listNatTy qType)

  let evalLam ← withLocalDeclD `v listQTy fun vVar => do
    mkLambdaFVars #[vVar] (← mkAppM ``evalAffine #[vVar, varsExpr])
  let hsExpr ← mkAppM ``List.map #[evalLam, hExpr]
  let lhsFold ← mkAppM ``evalInvProd #[hsExpr, initMExpr]
  let rhsFold ← mkAppM ``evalTerms #[hsExpr, targetExpr]
  let hFoldEq ← mkAppM ``Eq #[lhsFold, rhsFold]

  -- Prove hnz : ∀ j < H.length, evalAffine (H.getD j []) vars ≠ 0
  let hnzTy ← withLocalDeclD `j (mkConst ``Nat) fun jVar => do
    let hLen ← mkAppM ``List.length #[hExpr]
    let hjTy ← mkAppM ``LT.lt #[jVar, hLen]
    withLocalDeclD `hj hjTy fun hjVar => do
      let emptyQ := mkListLit qType []
      let hGet ← mkAppM ``List.getD #[hExpr, jVar, emptyQ]
      let evalE ← mkAppM ``evalAffine #[hGet, varsExpr]
      let zeroRat := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Rat) (mkRawNatLit 0)
        (mkApp (mkConst ``Rat.instOfNat) (mkRawNatLit 0))
      let neZero ← mkAppM ``Ne #[evalE, zeroRat]
      mkForallFVars #[jVar, hjVar] neZero
  let hnzMVar ← mkFreshExprMVar hnzTy

  let savedGoals ← getGoals
  setGoals [hnzMVar.mvarId!]
  evalTactic (← `(tactic| intro _ hj; try simp only [List.length_cons, List.length_nil] at hj))
  for _ in [:H.size] do
    evalTactic (← `(tactic| cases ‹Nat›))
    evalTactic (← `(tactic|
      (dsimp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        evalAffine, evalAffine.dot, qToRat]
       try rw [rat_q_neg_div_one]
       try rw [rat_q_pos_div_one]
       try (simp only [rat_div_one, rat_one_mul, Rat.add_zero, Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_comm, Rat.add_assoc] at *)
       try assumption
       try grind)))
    evalTactic (← `(tactic| try simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at *))
  evalTactic (← `(tactic| omega))

  let hinitProof ← mkEqRefl (mkNatExpr H.size)
  let hverProof ← mkEqRefl (mkConst ``Bool.true)
  let hFoldProof ← mkAppM ``fold_dag_sound
    #[hExpr, varsExpr, initMExpr, stepsExpr, targetExpr, hinitProof, hnzMVar, hverProof]

  -- Assert hFoldProof as a local hypothesis `hFold`
  setGoals savedGoals
  let goal ← getMainGoal
  let goal' ← goal.assert `hFold hFoldEq hFoldProof
  let (_, goal'') ← goal'.intro1P
  setGoals [goal'']
  let hFoldId := mkIdent `hFold

  -- Unfold `evalInvProd`, `evalTerms`, `List.map` on `hFold` (keeping `evalAffine` intact)
  evalTactic (← `(tactic|
    simp only [List.map_cons, List.map_nil, evalInvProd, evalTerms] at $hFoldId:ident))

  -- Prove and rewrite each `evalAffine H[j] vars = H_exprs[j]` cleanly via `assert`
  for j in [:H.size] do
    let vecE := mkListLit qType (H[j]!.toList.map fun (p, q) => mkQExpr p q)
    let evalJ ← mkAppM ``evalAffine #[vecE, varsExpr]
    let eqJ ← mkAppM ``Eq #[evalJ, H_exprs[j]!]
    let mv ← mkFreshExprMVar eqJ
    let curG ← getMainGoal
    setGoals [mv.mvarId!]
    evalTactic (← `(tactic|
      (dsimp only [evalAffine, evalAffine.dot, qToRat]
       try rw [rat_q_neg_div_one]
       try rw [rat_q_pos_div_one]
       simp only [rat_div_one, rat_one_mul, Rat.add_zero, Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_comm, Rat.add_assoc]
       try rfl
       try grind)))
    let g1 ← curG.assert `hAffTmp eqJ mv
    let (_, g2) ← g1.intro1P
    setGoals [g2]
    let hAffId := mkIdent `hAffTmp
    evalTactic (← `(tactic| rw [$hAffId:ident] at $hFoldId:ident; clear $hAffId:ident))

  -- Pass 1: split all `(A * B)⁻¹` and `1 / A` BEFORE any distribution so denominators stay atomic!
  evalTactic (← `(tactic|
    try simp only [qToRat, rat_q_int_one, rat_q_neg_int_one, rat_one_div, rat_div_eq_mul_inv,
      rat_q_int_inv_one, rat_q_neg_int_inv_one, rat_inv_mul, rat_inv_pow, rat_pow_one,
      rat_pow_zero, rat_pow_succ_mul] at $hFoldId:ident ⊢))
  -- Pass 2: distribute products of sums of already-reduced terms and clean ±1 / 0
  evalTactic (← `(tactic|
    try simp only [Rat.sub_eq_add_neg, rat_neg_add, rat_natCast_one, rat_inv_one, rat_neg_one_mul,
      rat_mul_one, rat_one_mul, rat_add_zero, rat_zero_add, Rat.mul_add, Rat.add_mul,
      Rat.mul_neg, Rat.neg_mul, Rat.neg_neg] at $hFoldId:ident ⊢))
  evalTactic (← `(tactic|
    first
    | exact $hFoldId:ident
    | (refine Eq.trans ?_ (Eq.trans $hFoldId:ident ?_) <;> try ac_rfl; try grind)
    | (rw [$hFoldId:ident]; try ac_rfl; try grind)))

private def parseGateOp? (e : Expr) : Option FoldLean.BitVec.GateOp :=
  if e.isConstOf ``FoldLean.BitVec.GateOp.buf then some .buf
  else if e.isConstOf ``FoldLean.BitVec.GateOp.not then some .not
  else if e.isConstOf ``FoldLean.BitVec.GateOp.and then some .and
  else if e.isConstOf ``FoldLean.BitVec.GateOp.nand then some .nand
  else if e.isConstOf ``FoldLean.BitVec.GateOp.xor then some .xor
  else if e.isConstOf ``FoldLean.BitVec.GateOp.xnor then some .xnor
  else if e.isConstOf ``FoldLean.BitVec.GateOp.or then some .or
  else if e.isConstOf ``FoldLean.BitVec.GateOp.nor then some .nor
  else none

private def parseGate? (e : Expr) : MetaM (Option FoldLean.BitVec.Gate) := do
  let e ← whnf e
  if e.isAppOfArity ``FoldLean.BitVec.Gate.mk 4 then
    let args := e.getAppArgs
    let opE ← whnf args[0]!
    let some op := parseGateOp? opE | return none
    let some out := (← whnf args[1]!).rawNatLit? | return none
    let some in0 := (← whnf args[2]!).rawNatLit? | return none
    let some in1 := (← whnf args[3]!).rawNatLit? | return none
    return some ⟨op, out, in0, in1⟩
  return none

private partial def parseGateList? (e : Expr) : MetaM (Option (Array FoldLean.BitVec.Gate)) := do
  let mut cur := e
  let mut acc := #[]
  while true do
    cur ← whnf cur
    if cur.isAppOfArity ``List.nil 1 then
      return some acc
    else if cur.isAppOfArity ``List.cons 3 then
      let args := cur.getAppArgs
      let some g ← parseGate? args[1]! | return none
      acc := acc.push g
      cur := args[2]!
    else
      return none
  return none

private def compressToMacros (gs : Array FoldLean.BitVec.Gate) : Array FoldLean.BitVec.MacroStep := Id.run do
  let mut out := #[]
  let mut i := 0
  let n := gs.size
  while i < n do
    if i + 4 < n then
      let g0 := gs[i]!
      let g1 := gs[i + 1]!
      let g2 := gs[i + 2]!
      let g3 := gs[i + 3]!
      let g4 := gs[i + 4]!
      if g0.op == .or && g1.op == .and && g2.op == .and && g3.op == .xor && g4.op == .xor &&
         g0.in0 == g2.out && g0.in1 == g1.out &&
         g1.in0 == g4.out && g1.in1 == g3.in1 &&
         g2.in0 == g4.in0 && g2.in1 == g4.in1 &&
         g3.in0 == g4.out && g0.out != g3.out &&
         g0.out < 1048575 && g3.out < 1048575 then
        out := out.push (.fa g0.out g1.out g2.out g3.out g4.out g4.in0 g4.in1 g3.in1)
        i := i + 5
        continue
    if i + 1 < n then
      let g0 := gs[i]!
      let g1 := gs[i + 1]!
      if g0.op == .and && g1.op == .xor &&
         g0.in0 == g1.in0 && g0.in1 == g1.in1 && g0.out != g1.out &&
         g0.out < 1048575 && g1.out < 1048575 then
        out := out.push (.ha g0.out g1.out g0.in0 g0.in1)
        i := i + 2
        continue
    out := out.push (.gate gs[i]!)
    i := i + 1
  return out

private def macroStepToExpr (m : FoldLean.BitVec.MacroStep) : Expr :=
  match m with
  | .gate g =>
    let opE := match g.op with
      | .buf => mkConst ``FoldLean.BitVec.GateOp.buf
      | .not => mkConst ``FoldLean.BitVec.GateOp.not
      | .and => mkConst ``FoldLean.BitVec.GateOp.and
      | .nand => mkConst ``FoldLean.BitVec.GateOp.nand
      | .xor => mkConst ``FoldLean.BitVec.GateOp.xor
      | .xnor => mkConst ``FoldLean.BitVec.GateOp.xnor
      | .or => mkConst ``FoldLean.BitVec.GateOp.or
      | .nor => mkConst ``FoldLean.BitVec.GateOp.nor
    let gateE := mkAppN (mkConst ``FoldLean.BitVec.Gate.mk)
      #[opE, mkNatLit g.out, mkNatLit g.in0, mkNatLit g.in1]
    mkApp (mkConst ``FoldLean.BitVec.MacroStep.gate) gateE
  | .ha c s x y =>
    mkAppN (mkConst ``FoldLean.BitVec.MacroStep.ha)
      #[mkNatLit c, mkNatLit s, mkNatLit x, mkNatLit y]
  | .fa cout c2 c1 s t1 x y cin =>
    mkAppN (mkConst ``FoldLean.BitVec.MacroStep.fa)
      #[mkNatLit cout, mkNatLit c2, mkNatLit c1, mkNatLit s, mkNatLit t1,
        mkNatLit x, mkNatLit y, mkNatLit cin]

/--
`fold_bv_mul` discharges hardware multiplier equivalence goals of the form:
- `evalBits env zBits = evalBits env aBits * evalBits env bBits` (given `ValidEnv env` and `GatesHold env gatesRev` in context), or
- `verifyMulExact gatesRev aBits bBits zBits = true`,
by applying `FoldLean.BitVec.verifyMulExact_sound` and handing `Eq.refl true` directly to Lean's kernel
(skipping slow `MetaM` `isDefEq` reduction).
-/
elab "fold_bv_mul" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  if let some (_, lhs, rhs) := tgt.eq? then
    if lhs.isAppOfArity ``FoldLean.BitVec.verifyMulExact 4 && rhs.isConstOf ``Bool.true then
      goal.assign (mkAppN (mkConst ``Eq.refl [1]) #[mkConst ``Bool, mkConst ``Bool.true])
      return
    if rhs.isAppOf ``HMul.hMul then
      let mut hEnvOpt : Option Expr := none
      let mut hGatesOpt : Option (Expr × Expr) := none
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``FoldLean.BitVec.ValidEnv 1 then
          hEnvOpt := some ldecl.toExpr
        else if ty.isAppOfArity ``FoldLean.BitVec.GatesHold 2 then
          let gs := ty.getAppArgs[1]!
          hGatesOpt := some (gs, ldecl.toExpr)
      let some hEnv := hEnvOpt | throwError "fold_bv_mul: missing hypothesis `ValidEnv env` in context"
      let some (gatesRev, hGates) := hGatesOpt | throwError "fold_bv_mul: missing hypothesis `GatesHold env gatesRev` in context"
      let lhsArgs := lhs.getAppArgs
      let rhsArgs := rhs.getAppArgs
      if lhsArgs.size == 2 && rhsArgs.size >= 6 then
        let env := lhsArgs[0]!
        let zBits := lhsArgs[1]!
        let mulL := rhsArgs[4]!
        let mulR := rhsArgs[5]!
        if mulL.isAppOfArity ``FoldLean.BitVec.evalBits 2 && mulR.isAppOfArity ``FoldLean.BitVec.evalBits 2 then
          let aBits := mulL.getAppArgs[1]!
          let bBits := mulR.getAppArgs[1]!
          let reflTrue := mkAppN (mkConst ``Eq.refl [1]) #[mkConst ``Bool, mkConst ``Bool.true]
          if let some gsArr ← parseGateList? gatesRev then
            let macros := compressToMacros gsArr
            let macroType := mkConst ``FoldLean.BitVec.MacroStep
            let macrosExpr := mkListLit macroType (macros.toList.map macroStepToExpr)
            let prf := mkAppN (mkConst ``FoldLean.BitVec.verifyMulMacro_sound)
              #[env, hEnv, macrosExpr, gatesRev, aBits, bBits, zBits, hGates, reflTrue]
            goal.assign prf
            return
          let prf := mkAppN (mkConst ``FoldLean.BitVec.verifyMulExact_sound)
            #[env, hEnv, gatesRev, aBits, bBits, zBits, hGates, reflTrue]
          goal.assign prf
          return
  throwError "fold_bv_mul: expected goal `evalBits env zBits = evalBits env aBits * evalBits env bBits` or `verifyMulExact ... = true`"

private partial def exprToDetExpr (e : Expr) : StateT (Array Expr) MetaM FoldLean.Det.DetExpr := do
  let e ← instantiateMVars e
  if let some n := e.rawNatLit? then
    return .const n 0
  match_expr e with
  | OfNat.ofNat _ n _ =>
    if let some nv := n.rawNatLit? then
      return .const nv 0
  | Neg.neg _ _ a =>
    return .neg (← exprToDetExpr a)
  | HAdd.hAdd _ _ _ _ a b =>
    return .add (← exprToDetExpr a) (← exprToDetExpr b)
  | HSub.hSub _ _ _ _ a b =>
    return .sub (← exprToDetExpr a) (← exprToDetExpr b)
  | HMul.hMul _ _ _ _ a b =>
    return .mul (← exprToDetExpr a) (← exprToDetExpr b)
  | _ => pure ()
  if e.isAppOfArity ``FoldLean.Det.det2 4 then
    let args := e.getAppArgs
    return .det2 (← exprToDetExpr args[0]!) (← exprToDetExpr args[1]!)
                 (← exprToDetExpr args[2]!) (← exprToDetExpr args[3]!)
  if e.isAppOfArity ``FoldLean.Det.det3 9 then
    let args := e.getAppArgs
    return .det3 (← exprToDetExpr args[0]!) (← exprToDetExpr args[1]!) (← exprToDetExpr args[2]!)
                 (← exprToDetExpr args[3]!) (← exprToDetExpr args[4]!) (← exprToDetExpr args[5]!)
                 (← exprToDetExpr args[6]!) (← exprToDetExpr args[7]!) (← exprToDetExpr args[8]!)
  if e.isAppOfArity ``FoldLean.Det.det4 16 then
    let args := e.getAppArgs
    let mut xs : Array FoldLean.Det.DetExpr := #[]
    for i in [:16] do xs := xs.push (← exprToDetExpr args[i]!)
    return .det4 xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]! xs[7]!
                 xs[8]! xs[9]! xs[10]! xs[11]! xs[12]! xs[13]! xs[14]! xs[15]!
  if e.isAppOfArity ``FoldLean.Det.det5 25 then
    let args := e.getAppArgs
    let mut xs : Array FoldLean.Det.DetExpr := #[]
    for i in [:25] do xs := xs.push (← exprToDetExpr args[i]!)
    return .det5 xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!
                 xs[5]! xs[6]! xs[7]! xs[8]! xs[9]!
                 xs[10]! xs[11]! xs[12]! xs[13]! xs[14]!
                 xs[15]! xs[16]! xs[17]! xs[18]! xs[19]!
                 xs[20]! xs[21]! xs[22]! xs[23]! xs[24]!
  let atoms ← get
  if let some idx := atoms.findIdx? (· == e) then
    return .var idx
  let idx := atoms.size
  set (atoms.push e)
  return .var idx

private partial def detExprToLeanExpr : FoldLean.Det.DetExpr → Expr
  | .const p n => mkAppN (mkConst ``FoldLean.Det.DetExpr.const) #[mkNatLit p, mkNatLit n]
  | .var i     => mkApp (mkConst ``FoldLean.Det.DetExpr.var) (mkNatLit i)
  | .neg e     => mkApp (mkConst ``FoldLean.Det.DetExpr.neg) (detExprToLeanExpr e)
  | .add a b   => mkAppN (mkConst ``FoldLean.Det.DetExpr.add) #[detExprToLeanExpr a, detExprToLeanExpr b]
  | .sub a b   => mkAppN (mkConst ``FoldLean.Det.DetExpr.sub) #[detExprToLeanExpr a, detExprToLeanExpr b]
  | .mul a b   => mkAppN (mkConst ``FoldLean.Det.DetExpr.mul) #[detExprToLeanExpr a, detExprToLeanExpr b]
  | .det2 a11 a12 a21 a22 =>
    mkAppN (mkConst ``FoldLean.Det.DetExpr.det2)
      #[detExprToLeanExpr a11, detExprToLeanExpr a12, detExprToLeanExpr a21, detExprToLeanExpr a22]
  | .det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 =>
    mkAppN (mkConst ``FoldLean.Det.DetExpr.det3)
      #[detExprToLeanExpr a11, detExprToLeanExpr a12, detExprToLeanExpr a13,
        detExprToLeanExpr a21, detExprToLeanExpr a22, detExprToLeanExpr a23,
        detExprToLeanExpr a31, detExprToLeanExpr a32, detExprToLeanExpr a33]
  | .det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 =>
    mkAppN (mkConst ``FoldLean.Det.DetExpr.det4)
      #[detExprToLeanExpr a11, detExprToLeanExpr a12, detExprToLeanExpr a13, detExprToLeanExpr a14,
        detExprToLeanExpr a21, detExprToLeanExpr a22, detExprToLeanExpr a23, detExprToLeanExpr a24,
        detExprToLeanExpr a31, detExprToLeanExpr a32, detExprToLeanExpr a33, detExprToLeanExpr a34,
        detExprToLeanExpr a41, detExprToLeanExpr a42, detExprToLeanExpr a43, detExprToLeanExpr a44]
  | .det5 a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35
          a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 =>
    mkAppN (mkConst ``FoldLean.Det.DetExpr.det5)
      #[detExprToLeanExpr a11, detExprToLeanExpr a12, detExprToLeanExpr a13, detExprToLeanExpr a14, detExprToLeanExpr a15,
        detExprToLeanExpr a21, detExprToLeanExpr a22, detExprToLeanExpr a23, detExprToLeanExpr a24, detExprToLeanExpr a25,
        detExprToLeanExpr a31, detExprToLeanExpr a32, detExprToLeanExpr a33, detExprToLeanExpr a34, detExprToLeanExpr a35,
        detExprToLeanExpr a41, detExprToLeanExpr a42, detExprToLeanExpr a43, detExprToLeanExpr a44, detExprToLeanExpr a45,
        detExprToLeanExpr a51, detExprToLeanExpr a52, detExprToLeanExpr a53, detExprToLeanExpr a54, detExprToLeanExpr a55]

/--
`fold_det` proves symbolic determinant, Desnanot-Jacobi condensation, Eagon-Northcott
minor syzygy, and Grassmannian Plücker identities over `Rat` by compiling both sides
into a packed base-16 `DPoly` normal form verified via `FoldLean.Det.verifyDetExprEq_sound`
directly in Lean's kernel (`Eq.refl`), bypassing `grind` / Buchberger blowup.
-/
elab "fold_det" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  if let some (_, lhs, rhs) := tgt.eq? then
    let ((lhsAst, rhsAst), atoms) ← (do
      let l ← exprToDetExpr lhs
      let r ← exprToDetExpr rhs
      return (l, r)).run #[]
    let envExpr := mkApp (mkConst ``FoldLean.Det.listEnv) (mkListLit (mkConst ``Rat) atoms.toList)
    let lhsE := detExprToLeanExpr lhsAst
    let rhsE := detExprToLeanExpr rhsAst
    let reflTrue := mkAppN (mkConst ``Eq.refl [1]) #[mkConst ``Bool, mkConst ``Bool.true]
    let prf := mkAppN (mkConst ``FoldLean.Det.verifyDetExprEq_sound) #[envExpr, lhsE, rhsE, reflTrue]
    goal.assign prf
    return
  throwError "fold_det: expected equality goal over `Rat`"

end FoldLean.Tactic

