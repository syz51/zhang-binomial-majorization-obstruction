import Mathlib.Tactic
import ZhangMajorization.Defs

/-!
# Proof-Free Theorem Specification (`Statement.lean`)

Contains the proof-free statements of all 4 original Table A theorems checked by
`comparator.json` against `Solution.lean` across five independent Lean 4 kernels in three
languages. Known/classical prerequisites and supporting examples (Table B in `INDEX.md`)
remain proved inside `Solution.lean` and are checked by `lake build --wfail`, `leanchecker`,
`leanchecker-paranoid`, and `lean4lean`, but are deliberately excluded here so headline
comparator counts reflect only genuine original results.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace ZhangMajorization

theorem zhang_conj55_d2_even_matrix {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n : ℕ) :
    ∃ (hH : ((A + B) ^ (2 * n)).IsHermitian)
      (hR : (symmBinomialOpC A B (2 * n)).IsHermitian),
      weakMaj2 hH hR := by
  sorry

theorem zhang_conj55_d2_odd_iff_matrix {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hnc : A * B ≠ B * A)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (hH : ((A + B) ^ (2 * n + 1)).IsHermitian)
      (hR : (symmBinomialOpC A B (2 * n + 1)).IsHermitian),
      (weakMaj2 hH hR ↔ 0 ≤ ((A + B).trace).re) ∧
      (((A + B).trace).re < 0 →
        ((symmBinomialOpC A B (2 * n + 1)).trace).re < (((A + B) ^ (2 * n + 1)).trace).re) := by
  sorry

theorem tridiagonal_degenerate_top_d5_d6 (h1 h3 a11 a22 a33 a b : ℝ) :
    let H : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(h1 : ℂ), (h1 : ℂ), (h3 : ℂ)]
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      !![(a11 : ℂ), (a : ℂ), 0; (a : ℂ), (a22 : ℂ), (b : ℂ); 0, (b : ℂ), (a33 : ℂ)]
    let B : Matrix (Fin 3) (Fin 3) ℂ := H - A
    (symmBinomialOpC A B 5 - H ^ 5) 0 0 = ((-6 * a ^ 2 * b ^ 2 * (h1 - h3) : ℝ) : ℂ) ∧
      (symmBinomialOpC A B 6 - H ^ 6) 0 0 =
        ((-2 * a ^ 2 * b ^ 2 * (h1 - h3) * (13 * h1 + 5 * h3) : ℝ) : ℂ) := by
  sorry

theorem zhang_thm53_commutator_sos_nonexistence_k5_k6 :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![3, 1, 0; 1, 3, 1; 0, 1, 1]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![3, -1, 0; -1, (149 / 50 : ℂ), -1; 0, -1, 1]
    let H : Matrix (Fin 3) (Fin 3) ℂ := A + B
    let X : Matrix (Fin 3) (Fin 3) ℂ := A - B
    let E1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    A.PosDef ∧ B.PosDef ∧ H = Matrix.diagonal ![(6 : ℂ), (299 / 50 : ℂ), 2] ∧
      ((E1 * (symmBinomialOpC A B 5 - H ^ 5)).trace).re = -145562 / 15625 ∧
      ((E1 * (symmBinomialOpC A B 6 - H ^ 6)).trace).re = -649928561 / 1250000 ∧
      (∀ (m l : ℕ) (c : Fin m → ℝ) (_hc : ∀ j, 0 ≤ c j)
         (f : Fin m → ℝ → ℝ) (_hf : ∀ j, Monotone (f j))
         (W : Fin l → Matrix (Fin 3) (Fin 3) ℂ),
         let decomp : Matrix (Fin 3) (Fin 3) ℂ :=
           (∑ j : Fin m, (c j : ℂ) •
             let Fj : Matrix (Fin 3) (Fin 3) ℂ :=
               Matrix.diagonal ![(f j 6 : ℂ), (f j (299 / 50) : ℂ), (f j 2 : ℂ)]
             (X * (X * Fj - Fj * X) - (X * Fj - Fj * X) * X))
           + ∑ q : Fin l, (W q)ᴴ * W q
         decomp ≠ symmBinomialOpC A B 5 - H ^ 5 ∧
         decomp ≠ symmBinomialOpC A B 6 - H ^ 6) ∧
      (∀ (m l : ℕ) (c : Fin m → ℝ) (_hc : ∀ j, 0 ≤ c j)
         (f : Fin m → ℝ → ℝ) (_hf : ∀ j, MonotoneOn (f j) (Set.Ici 0))
         (W : Fin l → Matrix (Fin 3) (Fin 3) ℂ),
         let decompEven : Matrix (Fin 3) (Fin 3) ℂ :=
           (∑ j : Fin m, (c j : ℂ) •
             let Fj : Matrix (Fin 3) (Fin 3) ℂ :=
               Matrix.diagonal ![(f j (6 ^ 2) : ℂ), (f j ((299 / 50) ^ 2) : ℂ), (f j (2 ^ 2) : ℂ)]
             (X * (X * Fj - Fj * X) - (X * Fj - Fj * X) * X))
           + ∑ q : Fin l, (W q)ᴴ * W q
         decompEven ≠ symmBinomialOpC A B 6 - H ^ 6) := by
  sorry

end ZhangMajorization
