import Mathlib.Tactic
import ZhangMajorization.Defs

/-!
# Proof-Free Theorem Specification (`Statement.lean`)

Contains the proof-free statements of all 9 theorems checked by `comparator.json`
against `Solution.lean` across five independent Lean 4 kernels in three languages.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

universe u

namespace ZhangMajorization

theorem zhang_commuting_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hcomm : A * B = B * A) (k : ℕ) :
    symmBinomialOpC A B k = (A + B) ^ k := by
  sorry

theorem zhang_conj55_d2_even_matrix {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n : ℕ) :
    ∃ (hH : ((A + B) ^ (2 * n)).IsHermitian)
      (hR : (symmBinomialOpC A B (2 * n)).IsHermitian),
      weakMaj2 hH hR := by
  sorry

theorem zhang_conj55_d2_odd_nonneg_trace_matrix {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (htr : 0 ≤ ((A + B).trace).re) (n : ℕ) :
    ∃ (hH : ((A + B) ^ (2 * n + 1)).IsHermitian)
      (hR : (symmBinomialOpC A B (2 * n + 1)).IsHermitian),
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

theorem zhang_conj55_d3_pos_trace_odd_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![4, 0, 0; 0, 0, 0; 0, 0, -2]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 0, 1, 0]
    A.IsHermitian ∧ B.IsHermitian ∧ ((A + B).trace).re = 2 ∧
      (∀ n : ℕ, 2 ≤ n →
        ((symmBinomialOpC A B (2 * n + 1)).trace).re < (((A + B) ^ (2 * n + 1)).trace).re) ∧
      ((symmBinomialOpC A B 5 - (A + B) ^ 5).trace).re = -40 := by
  sorry

theorem f_fourth_pos_separates_km9_from_weak_maj_matrix :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let fH : Matrix (Fin 2) (Fin 2) ℂ := (A + B) ^ 3 - (10 : ℂ) • (A + B) + ((1 / 100 : ℝ) : ℂ) • (A + B) ^ 4
    let Rf : Matrix (Fin 2) (Fin 2) ℂ :=
      symmBinomialOpC A B 3 - (10 : ℂ) • symmBinomialOpC A B 1 + ((1 / 100 : ℝ) : ℂ) • symmBinomialOpC A B 4
    ∃ (hfH : fH.IsHermitian) (hRf : Rf.IsHermitian),
      (fH.trace).re = 2 / 25 ∧ (Rf.trace).re = 4 / 25 ∧ (fH.trace).re < (Rf.trace).re ∧
      hfH.eigenvalues₀ 0 = 1 / 25 + 8 * Real.sqrt 2 ∧
      hRf.eigenvalues₀ 0 = 2 / 25 + 6 * Real.sqrt 2 ∧
      hRf.eigenvalues₀ 0 < hfH.eigenvalues₀ 0 := by
  sorry

theorem zhang_lemma23_top_proj_nonneg {n : Type u} [Fintype n] [DecidableEq n]
    {F X E : Matrix n n ℂ} (hF : F.IsHermitian) (hX : X.IsHermitian)
    (hE : E.IsHermitian) (hE2 : E * E = E) {lam : ℝ}
    (hFE : F * E = (lam : ℂ) • E) (hle : ((lam : ℂ) • 1 - F).PosSemidef) :
    0 ≤ ((E * (X * (X * F - F * X) - (X * F - F * X) * X)).trace).re := by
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
