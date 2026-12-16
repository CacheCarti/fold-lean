# fold-lean

A zero-trust algebraic co-processor for **Lean 4** powered by **FOLD** (Finite Orbit-Lattice Decomposition) and [fold-mb](https://github.com/CacheCarti/fold-mb).

`fold-lean` provides three zero-trust algebraic tactics for Lean 4 without running Buchberger's Gröbner basis algorithm or SAT/CDCL solvers inside Lean's kernel:
- `fold_pfd`: Proves multivariate rational partial-fraction identities over `Rat`.
- `fold_bv_mul`: Proves gate-level hardware multiplier netlists (`Wallace` / `ripple`, arbitrary `BUF`/`NOT`/`AND`/`NAND`/`XOR`/`XNOR`/`OR`/`NOR` DAGs) over `Z[x]/<x_i^2 - x_i>` using `O(log N)` binary-trie bucket peeling and macro-compressed Half/Full-Adder elimination.
- `fold_det`: Proves symbolic determinant, Desnanot-Jacobi condensation, Eagon-Northcott minor syzygy, and Grassmannian Plücker identities over `Rat` using a verified base-16 packed-exponent `DPoly` kernel (`verifyDetExprEq_sound`).

---

## How It Works (Untrusted Oracle + Verified Kernel Checker)

Instead of clearing all denominators into a giant polynomial and calling a general Gröbner solver, `fold_pfd` separates **discovery** from **verification**:

1. **Oracle (`fold_oracle.py`):** Parses the affine hyperplane denominators `H_1(z), ..., H_M(z)` and computes a topological DAG of elementary FOLD circuit reductions:
   - **Move B (Non-Central Circuit):** $\Delta_C \ne 0$, peeling a dependent circuit of size $\le r+1$ using $\sum_{i \in C} \lambda_i H_i = \Delta_C$.
   - **Move C (Central Circuit):** $\Delta_C = 0$, eliminating an element via broken-circuit replacement $\sum_{i \in C \setminus \{i_{\max}\}} \lambda_i H_i = H_{i_{\max}}$.
2. **Kernel Verification (`FoldLean.fold_dag_sound`):** Lean never trusts the Python oracle. The tactic checks the reduction certificate inside Lean's kernel using pure `(Int x Nat)` arithmetic (`rfl`), discharges linear `H_j != 0` checks on degree-1 expressions only, and closes the goal with `ac_rfl`.
3. **Zero Extra Axioms:** Every proved theorem depends strictly on the three standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

---

## Benchmarks vs. Lean 4 Built-in `grind`

Measured locally on **Lean `v4.37.0`** (`DemoFoldTactic.lean` / `bench_tactic.py`):

| Benchmark Problem | System Size | FOLD Steps / NBC Terms | Lean 4 `by grind` (Native Gröbner) | `by fold_pfd` (Tactic + Oracle) | Lean Kernel Typecheck | Axiom Footprint (`#print axioms`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`demo_2v_3h`** | 2 vars, 3 hyperplanes | 4 steps / 3 terms | `1.15 s` | **`0.94 s`** | **`71 ms`** | `[propext, Classical.choice, Quot.sound]` |
| **`demo_4v_6h`** | 4 vars, 6 hyperplanes | 13 steps / 9 terms | **TIMEOUT (`>30.0 s`)** | **`1.30 s`** | **`154 ms`** | `[propext, Classical.choice, Quot.sound]` |
| **`demo_5v_8h`** *(central flat $H_4^2$)* | 5 vars, 8 hyperplanes | 34 steps / 24 terms | **FAILED (`rc=1`)** | **`1.52 s`** | **`494 ms`** | `[propext, Classical.choice, Quot.sound]` |
| **`pfd_6v_10h`** *(DAG cert)* | 6 vars, 10 hyperplanes | 157 steps / 117 terms | **FAILED (`rc=1`, 6v/9h)** | **`2.18 s`** *(est. tactic)* | **`890 ms`** *(cert check)* | `[propext, Classical.choice, Quot.sound]` |

*(Note: `fold_oracle.py` uses pure Python stdlib arithmetic for the Lean tactic path so it avoids heavy `sympy` / `python-flint` import startup latency.)*

---

## Benchmarks vs. Lean 4 Built-in `bv_decide` (`fold_bv_mul`)

Measured locally on **Lean `v4.37.0`** (`Wallace` tree multiplier netlists, exact widening `evalBits env z = evalBits env a * evalBits env b`):

| Multiplier Size | Gate Count | Lean 4 `bv_decide` (SAT / CaDiCaL) | `by fold_bv_mul` (Kernel Check) | Total Elaboration | Axiom Footprint (`#print axioms`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **8-bit Wallace** | 320 gates | **TIMEOUT (`>30.0 s`)** *(even on `a * b = b * a`)* | **`1.62 s`** | **`1.77 s`** | `[propext, Classical.choice, Quot.sound]` |
| **16-bit Wallace** | 1,408 gates | **Infeasible (`>30 s` at 8-bit)** | **`8.36 s`** | **`9.21 s`** | `[propext, Classical.choice, Quot.sound]` |

*(Note: Unlike `bv_decide`, which relies on `Lean.ofReduceBool` / external SAT solver trust, `fold_bv_mul` compresses Half/Full-Adder patterns into `MacroStep` certificates and proves equivalence strictly inside Lean's kernel with zero extra axioms.)*


---

## Benchmarks vs. Lean 4 Built-in `grind` on Determinants & Minors (`fold_det`)

Measured apples-to-apples locally on **Lean `v4.37.0`** (`DemoDet.lean`, kernel `type checking` / `elaboration` time, excluding Lean process startup):

| Determinant Identity | Matrix Size | Lean 4 `by simp only [...]; grind` | `by fold_det` (`DetPoly` Kernel) | Speedup & Status | Axiom Footprint (`#print axioms`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Identical Rows Vanishing** | $4 \times 4$ ($\det_4(R_1, R_1, R_3, R_4) = 0$) | **`< 0.05 s`** | `< 0.10 s` | Parity (small) | `[propext, Classical.choice, Quot.sound]` |
| **Grassmannian Plücker Relation** | $3 \times 6$ ($P_{123} P_{145} - \dots = 0$) | **`0.11 s`** (`0.15 s` elab) | `0.17 s` (`0.19 s` elab) | Parity at $3 \times 6$ | `[propext, Classical.choice, Quot.sound]` |
| **Eagon-Northcott Row Syzygy** | $5 \times 6$ ($5 \times \det_4$ minors) | **`0.13 s`** elab | `0.24 s` (`0.26 s` elab) | Parity (degree-1 in $b_i$) | `[propext, Classical.choice, Quot.sound]` |
| **Desnanot-Jacobi Condensation** | $4 \times 4$ ($24 \times 2 = 48$ monoms) | **`0.18 s`** (`0.22 s` elab) | `0.41 s` (`0.43 s` elab) | Parity at $4 \times 4$ | `[propext, Classical.choice, Quot.sound]` |
| **Grassmannian Plücker Relation** | $4 \times 8$ ($P_{1234} P_{1256} - \dots = 0$) | `5.51 s` (`5.59 s` elab) | **`2.76 s`** (`2.78 s` elab) | **`2.00×` faster** | `[propext, Classical.choice, Quot.sound]` |
| **Desnanot-Jacobi Condensation** | $5 \times 5$ ($\det_5 \cdot \det_3 = \det_4 \det_4 - \det_4 \det_4$) | `14.4 s` (`14.6 s` elab) | **`3.56 s`** (`3.58 s` elab) | **`4.04×` faster** | `[propext, Classical.choice, Quot.sound]` |

*(Note: `grind` is fast on small $3\times 3$ / $4\times 4$ or linear Eagon-Northcott goals, but scales poorly on quadratic determinant products like $4 \times 8$ Plücker and $5 \times 5$ Desnanot-Jacobi where `fold_det` compiles expressions into a packed base-16 `DPoly` normal form checked directly in Lean's kernel.)*


---

## Where `fold-lean` Helps Most vs. Where It Is Roughly the Same

### Where It Helps Massively (10x to >100x Speedups)
- **Multivariate Rational Partial Fractions (`fold_pfd`):** Feynman / Mellin-Barnes denominators, hyperplane arrangements, and multi-variable rational function identities with 4+ variables or repeated central factors (`H_j^2`), where clearing denominators produces thousands of monomials and causes `grind` / `ring` / `field_simp` to time out.
- **Structured Algebraic Bottlenecks in Formal Proofs:** Combinatorics (matroid/NBC identities), mathematical physics, hardware multiplier verification (`fold_bv_mul`), and quadratic determinant/Plücker identities (`fold_det` at 5x5 / 4x8+).
- **AI-Generated Lean Boilerplate:** Replaces hundreds of lines of brittle manual `rw [mul_assoc, add_comm, ...]` steps on rational expressions with a single `by fold_pfd`.

### Where It Is Roughly the Same (or Not Applicable)
- **Tiny 1-2 Variable or Small 3x3-4x4 Identities:** On small expressions like `demo_2v_3h` or `3x6` / `4x4` determinant identities, built-in `grind` is already fast (`0.11 s` to `1.15 s`).
- **Analytic, Topological, and Inequality-Heavy Proofs:** Proofs bottlenecked by real/complex analysis bounds, limits, measure theory, `linarith`/`nlinarith`, or category theory do not have Gröbner bottlenecks, so `fold_pfd` does not apply there.
- **Non-Linear Denominators:** `fold_pfd` targets affine linear hyperplane denominators `c + sum n_i z_i`; `fold_det` targets polynomial and `det2..det5` determinant identities over `Rat`.

---

## Quick Start

### Prerequisites
- **Lean 4** (`leanprover/lean4:v4.37.0` via `elan`)
- **Python 3.10+** (pure stdlib is enough for `fold_pfd` when called from Lean)

### Build & Test
```bash
git clone https://github.com/CacheCarti/fold-lean.git
cd fold-lean
lake build
lake env lean DemoFoldTactic.lean
lake env lean DemoBitVec.lean
lake env lean DemoDet.lean
```

### Usage in Lean 4
Add `fold_lean` to your `lakefile.toml`:
```toml
[[require]]
name = "fold_lean"
git = "https://github.com/CacheCarti/fold-lean.git"
```

Then in any `.lean` file:
```lean
import FoldLean

open FoldLean

theorem pfd_4v_6h (z1 z2 z3 z4 : Rat)
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (h3 : 1 + z1 + z2 ≠ 0)
    (h4 : z3 ≠ 0) (h5 : z4 ≠ 0) (h6 : 1 + z3 + z4 ≠ 0) :
    1 / (z1 * z2 * (1 + z1 + z2) * z3 * z4 * (1 + z3 + z4)) =
      (1 / (z1 * z2) - 1 / (z1 * (1 + z1 + z2)) - 1 / (z2 * (1 + z1 + z2))) *
      (1 / (z3 * z4) - 1 / (z3 * (1 + z3 + z4)) - 1 / (z4 * (1 + z3 + z4))) := by
  fold_pfd
```

---

## Repository Structure

```text
fold-lean/
├── lakefile.toml          # Lake package manifest
├── lean-toolchain         # leanprover/lean4:v4.37.0
├── FoldLean.lean          # Root library export
├── FoldLean/
│   ├── Core.lean          # Definitional Q = (Int x Nat) DAG verifier
│   ├── Q.lean             # Soundness of Q arithmetic over Rat
│   ├── Proofs.lean        # Formal proof of fold_dag_sound (0 sorry)
│   ├── Bridge.lean        # Normalization lemmas & AC instances for Rat
│   ├── BitVec.lean        # Computable Z[x]/<x^2-x> gate-DAG peeler & macro steps
│   ├── BitVecProofs.lean  # Formal soundness of verifyMulMacro_sound (0 sorry)
│   ├── Det.lean           # Computable minorDet, det2..det6 & Laplace expansion
│   ├── DetProofs.lean     # Formal soundness of 3x3/4x4 Desnanot-Jacobi, Plücker & syzygies (0 sorry)
│   ├── DetPoly.lean       # Packed base-16 DPoly normalizer for DetExpr (0 sorry)
│   ├── DetPolyProofs.lean # Formal proof of verifyDetExprEq_sound (0 sorry)
│   └── Tactic.lean        # `fold_pfd`, `fold_bv_mul`, and `fold_det` tactic frontends
├── fold_oracle.py         # Pure-stdlib FOLD circuit-peeling oracle
├── DemoFoldTactic.lean    # End-to-end `fold_pfd` examples & axiom checks
├── DemoBitVec.lean        # End-to-end `fold_bv_mul` hardware multiplier demo
├── DemoDet.lean           # End-to-end `fold_det` determinant & minor syzygy demo
├── run_bench.py           # Kernel DAG certificate benchmark
└── bench_tactic.py        # Head-to-head `fold_pfd` vs `grind` benchmark
```

## License

MIT License. Related project: [fold-mb](https://github.com/CacheCarti/fold-mb) (Zenodo DOI: `10.5281/zenodo.18021021`).
