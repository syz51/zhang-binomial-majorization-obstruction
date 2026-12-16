import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Two self-contained flagship theorems stated **directly in raw Mathlib primitives**
(`Matrix.IsHermitian`, `Matrix.PosDef`, `Matrix.trace`, `Matrix.IsHermitian.eigenvalues₀`,
`Monotone`, `MonotoneOn`) with zero custom wrapper definitions in the theorem statements,
so any external auditor can verify the paper's two main theorems in five minutes without
opening `Defs.lean`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace ZhangMajorization.Headline

/-- **Headline Theorem 1 (Complete `2 × 2` Classification for Zhang's Conjecture 5.5):**
(i) For all `2 × 2` Hermitian matrices `A, B` and every `n : ℕ`,
    `(A + B)^{2n} ≺_w R_{2n}(A, B)` unconditionally.
(ii) For all noncommuting `2 × 2` Hermitian matrices `A, B` (`A * B ≠ B * A`) and every odd
     degree `2n + 1 ≥ 5` (`2 ≤ n`),
     `(A + B)^{2n+1} ≺_w R_{2n+1}(A, B) ↔ 0 ≤ Re tr(A + B)`,
     and whenever `Re tr(A + B) < 0`, strict trace failure
     `Re tr(R_{2n+1}(A, B)) < Re tr((A + B)^{2n+1})` holds. -/
theorem elementary_zhang_conj55_d2 :
    (∀ {A B : Matrix (Fin 2) (Fin 2) ℂ}, A.IsHermitian → B.IsHermitian → ∀ (n : ℕ),
      let R2n : Matrix (Fin 2) (Fin 2) ℂ :=
        (1 / 2 : ℂ) • ∑ p ∈ Finset.range (2 * n + 1),
          ((Nat.choose (2 * n) p : ℕ) : ℂ) • (A ^ p * B ^ (2 * n - p) + B ^ (2 * n - p) * A ^ p)
      ∃ (hH : ((A + B) ^ (2 * n)).IsHermitian) (hR : R2n.IsHermitian),
      hH.eigenvalues₀ 0 ≤ hR.eigenvalues₀ 0 ∧
        hH.eigenvalues₀ 0 + hH.eigenvalues₀ 1 ≤ hR.eigenvalues₀ 0 + hR.eigenvalues₀ 1) ∧
    (∀ {A B : Matrix (Fin 2) (Fin 2) ℂ}, A.IsHermitian → B.IsHermitian →
      A * B ≠ B * A → ∀ (n : ℕ), 2 ≤ n →
      let R2n1 : Matrix (Fin 2) (Fin 2) ℂ :=
        (1 / 2 : ℂ) • ∑ p ∈ Finset.range (2 * n + 1 + 1),
          ((Nat.choose (2 * n + 1) p : ℕ) : ℂ) •
            (A ^ p * B ^ (2 * n + 1 - p) + B ^ (2 * n + 1 - p) * A ^ p)
      ∃ (hH : ((A + B) ^ (2 * n + 1)).IsHermitian) (hR : R2n1.IsHermitian),
      ((hH.eigenvalues₀ 0 ≤ hR.eigenvalues₀ 0 ∧
        hH.eigenvalues₀ 0 + hH.eigenvalues₀ 1 ≤ hR.eigenvalues₀ 0 + hR.eigenvalues₀ 1) ↔
        0 ≤ ((A + B).trace).re) ∧
      (((A + B).trace).re < 0 → (R2n1.trace).re < (((A + B) ^ (2 * n + 1)).trace).re)) :=
  ⟨fun hA hB n => ZhangMajorization.zhang_conj55_d2_even_matrix hA hB n,
   fun hA hB hnc _n hn => ZhangMajorization.zhang_conj55_d2_odd_iff_matrix hA hB hnc hn⟩

/-- **Headline Theorem 2 (`3 × 3` Strictly Positive Definite Obstruction to Zhang Prop. 5.1 & Thm. 5.3):**
There exist explicit `3 × 3` strictly positive definite matrices `A, B > 0` with simple-spectrum
sum `H = A + B = diag(6, 299/50, 2)` and top spectral projection `E₁ = diag(1, 0, 0)` such that:
(i) `Re tr(E₁ (R_5 - H^5)) = -145562/15625 < 0` and `Re tr(E₁ (R_6 - H^6)) = -649928561/1250000 < 0`
    (directly obstructing Zhang Proposition 5.1);
(ii) Neither `R_5 - H^5` (with `F_j(H) = f_j(H)`, `f_j` nondecreasing on `ℝ`) nor `R_6 - H^6`
     (with `F_j(H) = f_j(H²)`, `f_j` nondecreasing on `[0, ∞)`) admits a decomposition of Zhang's
     Theorem 5.3 eq. (5.1) form `∑ c_j [X, [X, F_j(H)]] + ∑ W_qᴴ W_q` (`c_j ≥ 0`). -/
theorem elementary_zhang_3x3_spd_obstruction :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℂ),
      A.PosDef ∧ B.PosDef ∧
      A + B = Matrix.diagonal ![(6 : ℂ), (299 / 50 : ℂ), 2] ∧
      (let E1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
       let R5 : Matrix (Fin 3) (Fin 3) ℂ :=
         (1 / 2 : ℂ) • ∑ p ∈ Finset.range (5 + 1),
           ((Nat.choose 5 p : ℕ) : ℂ) • (A ^ p * B ^ (5 - p) + B ^ (5 - p) * A ^ p)
       let R6 : Matrix (Fin 3) (Fin 3) ℂ :=
         (1 / 2 : ℂ) • ∑ p ∈ Finset.range (6 + 1),
           ((Nat.choose 6 p : ℕ) : ℂ) • (A ^ p * B ^ (6 - p) + B ^ (6 - p) * A ^ p)
       ((E1 * (R5 - (A + B) ^ 5)).trace).re = -145562 / 15625 ∧
       ((E1 * (R6 - (A + B) ^ 6)).trace).re = -649928561 / 1250000) ∧
      (∀ (m l : ℕ) (c : Fin m → ℝ) (_hc : ∀ j, 0 ≤ c j)
         (f : Fin m → ℝ → ℝ) (_hf : ∀ j, Monotone (f j))
         (W : Fin l → Matrix (Fin 3) (Fin 3) ℂ),
         let X : Matrix (Fin 3) (Fin 3) ℂ := A - B
         let R5 : Matrix (Fin 3) (Fin 3) ℂ :=
           (1 / 2 : ℂ) • ∑ p ∈ Finset.range (5 + 1),
             ((Nat.choose 5 p : ℕ) : ℂ) • (A ^ p * B ^ (5 - p) + B ^ (5 - p) * A ^ p)
         let decomp : Matrix (Fin 3) (Fin 3) ℂ :=
           (∑ j : Fin m, (c j : ℂ) •
             let Fj : Matrix (Fin 3) (Fin 3) ℂ :=
               Matrix.diagonal ![(f j 6 : ℂ), (f j (299 / 50) : ℂ), (f j 2 : ℂ)]
             (X * (X * Fj - Fj * X) - (X * Fj - Fj * X) * X))
           + ∑ q : Fin l, (W q)ᴴ * W q
         decomp ≠ R5 - (A + B) ^ 5) ∧
      (∀ (m l : ℕ) (c : Fin m → ℝ) (_hc : ∀ j, 0 ≤ c j)
         (f : Fin m → ℝ → ℝ) (_hf : ∀ j, MonotoneOn (f j) (Set.Ici 0))
         (W : Fin l → Matrix (Fin 3) (Fin 3) ℂ),
         let X : Matrix (Fin 3) (Fin 3) ℂ := A - B
         let R6 : Matrix (Fin 3) (Fin 3) ℂ :=
           (1 / 2 : ℂ) • ∑ p ∈ Finset.range (6 + 1),
             ((Nat.choose 6 p : ℕ) : ℂ) • (A ^ p * B ^ (6 - p) + B ^ (6 - p) * A ^ p)
         let decompEven : Matrix (Fin 3) (Fin 3) ℂ :=
           (∑ j : Fin m, (c j : ℂ) •
             let Fj : Matrix (Fin 3) (Fin 3) ℂ :=
               Matrix.diagonal ![(f j (6 ^ 2) : ℂ), (f j ((299 / 50) ^ 2) : ℂ), (f j (2 ^ 2) : ℂ)]
             (X * (X * Fj - Fj * X) - (X * Fj - Fj * X) * X))
           + ∑ q : Fin l, (W q)ᴴ * W q
         decompEven ≠ R6 - (A + B) ^ 6) := by
  have h := ZhangMajorization.zhang_thm53_commutator_sos_nonexistence_k5_k6
  dsimp only at h
  refine ⟨!![3, 1, 0; 1, 3, 1; 0, 1, 1], !![3, -1, 0; -1, (149 / 50 : ℂ), -1; 0, -1, 1],
    h.1, h.2.1, h.2.2.1, ⟨h.2.2.2.1, h.2.2.2.2.1⟩, ?_, h.2.2.2.2.2.2⟩
  intro m l c hc f hf W
  exact (h.2.2.2.2.2.1 m l c hc f hf W).1

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Headline Theorem 1: Pauli matrices `σ_z, σ_x` at degree `k = 4`
satisfy raw-Mathlib weak majorization `(σ_z + σ_x)^4 ≺_w R_4(σ_z, σ_x)`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let R4 : Matrix (Fin 2) (Fin 2) ℂ :=
      (1 / 2 : ℂ) • ∑ p ∈ Finset.range (2 * 2 + 1),
        ((Nat.choose (2 * 2) p : ℕ) : ℂ) • (A ^ p * B ^ (2 * 2 - p) + B ^ (2 * 2 - p) * A ^ p)
    ∃ (hH : ((A + B) ^ (2 * 2)).IsHermitian) (hR : R4.IsHermitian),
      hH.eigenvalues₀ 0 ≤ hR.eigenvalues₀ 0 ∧
        hH.eigenvalues₀ 0 + hH.eigenvalues₀ 1 ≤ hR.eigenvalues₀ 0 + hR.eigenvalues₀ 1 := by
  intro A B
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.conjTranspose_apply]
  exact elementary_zhang_conj55_d2.1 hA hB 2

/-- Non-vacuity witness for Headline Theorem 2: strict negativity of the top-projection traces
`Re tr(E₁ (R_5 - H^5)) < 0` and `Re tr(E₁ (R_6 - H^6)) < 0`, together with non-vanishing of
`R_5 - H^5` and `R_6 - H^6` (the `m = l = 0` specialization of nonexistence). -/
example :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℂ),
      A.PosDef ∧ B.PosDef ∧
      A + B = Matrix.diagonal ![(6 : ℂ), (299 / 50 : ℂ), 2] ∧
      let E1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
      let R5 : Matrix (Fin 3) (Fin 3) ℂ :=
        (1 / 2 : ℂ) • ∑ p ∈ Finset.range (5 + 1),
          ((Nat.choose 5 p : ℕ) : ℂ) • (A ^ p * B ^ (5 - p) + B ^ (5 - p) * A ^ p)
      let R6 : Matrix (Fin 3) (Fin 3) ℂ :=
        (1 / 2 : ℂ) • ∑ p ∈ Finset.range (6 + 1),
          ((Nat.choose 6 p : ℕ) : ℂ) • (A ^ p * B ^ (6 - p) + B ^ (6 - p) * A ^ p)
      ((E1 * (R5 - (A + B) ^ 5)).trace).re < 0 ∧
      ((E1 * (R6 - (A + B) ^ 6)).trace).re < 0 ∧
      (0 : Matrix (Fin 3) (Fin 3) ℂ) ≠ R5 - (A + B) ^ 5 ∧
      (0 : Matrix (Fin 3) (Fin 3) ℂ) ≠ R6 - (A + B) ^ 6 := by
  rcases elementary_zhang_3x3_spd_obstruction with ⟨A, B, hA, hB, hH, ⟨hd5, hd6⟩, hno5, hno6⟩
  refine ⟨A, B, hA, hB, hH, ?_, ?_, ?_, ?_⟩
  · rw [hd5]; norm_num
  · rw [hd6]; norm_num
  · have h5 := hno5 0 0 Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0
    dsimp only at h5
    rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, add_zero] at h5
    exact h5
  · have h6 := hno6 0 0 Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0
    dsimp only at h6
    rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, add_zero] at h6
    exact h6

end ZhangMajorization.Headline
