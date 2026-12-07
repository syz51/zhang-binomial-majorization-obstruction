import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Core Definitions (`ZhangMajorization.Defs`)

Minimal human-auditable definitions for the formalization (`Statement.lean` and `Solution.lean`):

1. `symmBinomialOpC`: complex symmetric binomial operator
   `R_k(A, B) = (1 / 2) ∑_{p=0}^k C(k, p) (A^p B^{k-p} + B^{k-p} A^p)` (used in `Statement.lean`);
2. `weakMaj2`: weak majorization `X ≺_w Y` on `2 × 2` Hermitian matrices in exact
   Mathlib `Matrix.IsHermitian.eigenvalues₀` (used in `Statement.lean`);
3. `frobSq`: squared Frobenius (Hilbert–Schmidt) norm `‖M‖_F² = Re tr(Mᴴ M)` (helper used in proof modules).
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace ZhangMajorization

section CoreDefs

variable {n : Type*} [Fintype n]

/-- Squared Frobenius (Hilbert–Schmidt) norm `‖M‖_F² = Re tr(Mᴴ M)`. -/
def frobSq (M : Matrix n n ℂ) : ℝ :=
  ((Mᴴ * M).trace).re

/-- Symmetric binomial power operator on `Matrix m m ℂ`:
`R_k(A, B) = (1 / 2) ∑_{p=0}^k C(k, p) (A^p B^{k-p} + B^{k-p} A^p)`. -/
noncomputable def symmBinomialOpC {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (k : ℕ) : Matrix m m ℂ :=
  (1 / 2 : ℂ) • ∑ p ∈ Finset.range (k + 1),
    ((Nat.choose k p : ℕ) : ℂ) • (A ^ p * B ^ (k - p) + B ^ (k - p) * A ^ p)

/-- Weak majorization `X ≺_w Y` on `2 × 2` Hermitian matrices in exact `IsHermitian.eigenvalues₀`. -/
def weakMaj2 {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : Prop :=
  hX.eigenvalues₀ 0 ≤ hY.eigenvalues₀ 0 ∧
    hX.eigenvalues₀ 0 + hX.eigenvalues₀ 1 ≤ hY.eigenvalues₀ 0 + hY.eigenvalues₀ 1

end CoreDefs

end ZhangMajorization
