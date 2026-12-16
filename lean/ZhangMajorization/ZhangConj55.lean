import ZhangMajorization.QubitBlochReduction

/-!
# Zhang Conjecture 5.5 (`d = 2`, Commuting Equality, `d = 3` Positive-Trace Failure) & `f⁽⁴⁾ > 0` Separation

Certifies on raw complex matrices (`Matrix (Fin 2) (Fin 2) ℂ` and `Matrix (Fin 3) (Fin 3) ℂ`):
1. `zhang_commuting_eq`: for any finite dimension and commuting `A, B` (`A * B = B * A`),
   `R_k(A, B) = (A + B)^k` for every `k : ℕ`.
2. `zhang_conj55_d2_even_matrix`: `(A + B)^{2n} ≺_w R_{2n}(A, B)` for all `A, B ∈ H₂` and `n : ℕ`.
3. `zhang_conj55_d2_odd_iff_matrix`: for noncommuting `A, B ∈ H₂` and `n ≥ 2`,
   `(A + B)^{2n+1} ≺_w R_{2n+1}(A, B) ↔ 0 ≤ Re tr(A + B)`.
4. `zhang_conj55_d3_pos_trace_odd_counterexample`: explicit `3 × 3` Hermitian pair
   `A = diag(4, 0, -2)`, `B = E₂₃ + E₃₂` with `Re tr(A + B) = 2 > 0` whose trace strictly fails
   `Re tr(R_{2n+1}(A, B)) < Re tr((A + B)^{2n+1})` for EVERY `n ≥ 2` (exact gap `-40` at `k = 5`).
5. `f_fourth_pos_separates_km9_from_weak_maj_matrix`: Pauli `f⁽⁴⁾ > 0` separation of trace
   dominance from weak majorization at `d = 2`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace ZhangMajorization

section ZhangConj55MatrixResolution

/-- **Table B (Known/Classical; Commuting Binomial Equality, All Dimensions `m`, All Degrees `k`):**
Whenever `A * B = B * A`, the symmetric binomial operator agrees identically with `(A + B)^k`
(formalized for completeness; excluded from `Statement.lean` and `comparator.json`). -/
theorem zhang_commuting_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hcomm : A * B = B * A) (k : ℕ) :
    symmBinomialOpC A B k = (A + B) ^ k := by
  have hc : Commute A B := hcomm
  unfold symmBinomialOpC
  have hterm : ∀ p ∈ Finset.range (k + 1),
      ((Nat.choose k p : ℕ) : ℂ) • (A ^ p * B ^ (k - p) + B ^ (k - p) * A ^ p) =
        (2 : ℂ) • (A ^ p * B ^ (k - p) * (Nat.choose k p : Matrix m m ℂ)) := by
    intro p _
    have hpow : B ^ (k - p) * A ^ p = A ^ p * B ^ (k - p) :=
      ((hc.pow_left p).pow_right (k - p)).eq.symm
    rw [hpow, ← two_smul ℂ (A ^ p * B ^ (k - p)), smul_smul, mul_comm _ (2 : ℂ), ← smul_smul]
    congr 1
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, smul_smul]
  norm_num
  exact (hc.add_pow k).symm

/-- Exact identification of `symmBinomialOpC` on the Bloch-plane pair `(A', B')` with the
real operator lift from `qubit_operator_lift_trace_and_bloch_norm`. -/
private lemma bloch_plane_pow_and_symmBinomialOpC (cA cB α β cosθ sinθ : ℝ)
    (hcs : cosθ ^ 2 + sinθ ^ 2 = 1) (k : ℕ) :
    let A' : Matrix (Fin 2) (Fin 2) ℂ := !![(cA + α : ℂ), 0; 0, (cA - α : ℂ)]
    let B' : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(cB + β * cosθ : ℂ), (β * sinθ : ℂ); (β * sinθ : ℂ), (cB - β * cosθ : ℂ)]
    let f : ℝ → ℝ := fun x => x ^ k
    let c := cA + cB
    let p := (1 + cosθ) / 2
    let q := (1 - cosθ) / 2
    let r := Real.sqrt (p * (α + β) ^ 2 + q * (α - β) ^ 2)
    let centerH := fEven f c r
    let radSqH := (fOdd f c r) ^ 2
    let centerR := p * fEven f c (α + β) + q * fEven f c (α - β)
    let radSqR := p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2
    (((A' + B') ^ k).trace).re = 2 * centerH ∧
      ((A' + B') ^ k - (centerH : ℂ) • 1) * ((A' + B') ^ k - (centerH : ℂ) • 1) = (radSqH : ℂ) • 1 ∧
      ((symmBinomialOpC A' B' k).trace).re = 2 * centerR ∧
      (symmBinomialOpC A' B' k - (centerR : ℂ) • 1) * (symmBinomialOpC A' B' k - (centerR : ℂ) • 1) =
        (radSqR : ℂ) • 1 := by
  intro A' B' f c p q r centerH radSqH centerR radSqR
  let Pp : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let Pm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  let Qp : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • !![((1 + cosθ : ℝ) : ℂ), (sinθ : ℂ); (sinθ : ℂ), ((1 - cosθ : ℝ) : ℂ)]
  let Qm : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • !![((1 - cosθ : ℝ) : ℂ), -(sinθ : ℂ); -(sinθ : ℂ), ((1 + cosθ : ℝ) : ℂ)]
  have hPp2 : Pp * Pp = Pp := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pp, Matrix.mul_apply, Fin.sum_univ_two]
  have hPm2 : Pm * Pm = Pm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pm, Matrix.mul_apply, Fin.sum_univ_two]
  have hPpPm : Pp * Pm = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pp, Pm, Matrix.mul_apply, Fin.sum_univ_two]
  have hPmPp : Pm * Pp = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pp, Pm, Matrix.mul_apply, Fin.sum_univ_two]
  have hPpPm_add : Pp + Pm = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pp, Pm]
  have hcsC : (cosθ : ℂ) ^ 2 + (sinθ : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hQp2 : Qp * Qp = Qp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Qp, Matrix.mul_apply, Fin.sum_univ_two];
        first | (ring; done) | linear_combination (1 / 4 : ℂ) * hcsC)
  have hQm2 : Qm * Qm = Qm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Qm, Matrix.mul_apply, Fin.sum_univ_two];
        first | (ring; done) | linear_combination (1 / 4 : ℂ) * hcsC)
  have hQpQm : Qp * Qm = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Qp, Qm, Matrix.mul_apply, Fin.sum_univ_two];
        first | (ring; done) | linear_combination -(1 / 4 : ℂ) * hcsC)
  have hQmQp : Qm * Qp = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Qp, Qm, Matrix.mul_apply, Fin.sum_univ_two];
        first | (ring; done) | linear_combination -(1 / 4 : ℂ) * hcsC)
  have hQpQm_add : Qp + Qm = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qp, Qm] <;> ring
  have hA_pow : ∀ m : ℕ, A' ^ m = ((cA + α : ℂ) ^ m) • Pp + ((cA - α : ℂ) ^ m) • Pm := by
    intro m; induction m with
    | zero => simp [hPpPm_add]
    | succ m ih =>
      have hA1 : A' = (cA + α : ℂ) • Pp + (cA - α : ℂ) • Pm := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A', Pp, Pm]
      rw [pow_succ, ih, hA1]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
      rw [pow_succ', pow_succ']
  have hB_pow : ∀ m : ℕ, B' ^ m = ((cB + β : ℂ) ^ m) • Qp + ((cB - β : ℂ) ^ m) • Qm := by
    intro m; induction m with
    | zero => simp [hQpQm_add]
    | succ m ih =>
      have hB1 : B' = (cB + β : ℂ) • Qp + (cB - β : ℂ) • Qm := by
        ext i j; fin_cases i <;> fin_cases j <;> (simp [B', Qp, Qm]; ring)
      rw [pow_succ, ih, hB1]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hQp2, hQm2, hQpQm, hQmQp, smul_zero, add_zero, zero_add]
      rw [pow_succ', pow_succ']
  have hp_nn : 0 ≤ p := by dsimp only [p]; nlinarith [sq_nonneg sinθ, sq_nonneg cosθ, hcs]
  have hq_nn : 0 ≤ q := by dsimp only [q]; nlinarith [sq_nonneg sinθ, sq_nonneg cosθ, hcs]
  have hr2 : r ^ 2 = p * (α + β) ^ 2 + q * (α - β) ^ 2 :=
    Real.sq_sqrt (add_nonneg (mul_nonneg hp_nn (sq_nonneg _)) (mul_nonneg hq_nn (sq_nonneg _)))
  have hH_sub_sq : ((A' + B') - (c : ℂ) • 1) * ((A' + B') - (c : ℂ) • 1) = ((r ^ 2 : ℝ) : ℂ) • 1 := by
    have hr2' : ((r ^ 2 : ℝ) : ℂ) = (α : ℂ) ^ 2 + (β : ℂ) ^ 2 + 2 * (α : ℂ) * (β : ℂ) * (cosθ : ℂ) := by
      rw [hr2]; dsimp only [p, q]; push_cast; ring
    rw [hr2']
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [A', B', c, Matrix.mul_apply, Fin.sum_univ_two];
        first | (ring; done) | linear_combination ((β : ℂ) ^ 2) * hcsC)
  have hH_pow : ∀ m : ℕ, (A' + B') ^ m =
      (fEven (fun x => x ^ m) c r : ℂ) • 1 +
        (if r = 0 then 0 else ((fOdd (fun x => x ^ m) c r / r : ℝ) : ℂ) • ((A' + B') - (c : ℂ) • 1)) := by
    set J := (A' + B') - (c : ℂ) • 1
    have hHJ : A' + B' = (c : ℂ) • 1 + J := by dsimp only [J]; abel
    have hJ2 : J * J = ((r ^ 2 : ℝ) : ℂ) • 1 := hH_sub_sq
    by_cases hr0 : r = 0
    · have hJ0 : J = 0 := by
        have hJ_tr : ((Jᴴ * J).trace).re = 0 := by
          have hJh : Jᴴ = J := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [J, A', B', c, Matrix.conjTranspose_apply]
          rw [hJh, hJ2, hr0]; simp
        ext i j
        have hsum : ∑ a : Fin 2, ∑ b : Fin 2, ‖J a b‖ ^ 2 = 0 := by
          have h1 : ((Jᴴ * J).trace).re = ∑ a : Fin 2, ∑ b : Fin 2, ‖J a b‖ ^ 2 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Complex.re_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          linarith
        have ha : ∑ b : Fin 2, ‖J i b‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
            hsum i (Finset.mem_univ i)
        have hab : ‖J i j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp ha j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hab)
      intro m
      simp only [hr0, ↓reduceIte, add_zero]
      rw [hHJ, hJ0, add_zero, smul_pow, one_pow]
      congr 1; simp [fEven]
    · intro m
      simp only [hr0, ↓reduceIte]
      induction m with
      | zero => simp [fEven, fOdd]
      | succ m ih =>
        rw [pow_succ, ih, hHJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one, hJ2]
        have hfe : fEven (fun x => x ^ (m + 1)) c r =
            c * fEven (fun x => x ^ m) c r + r * fOdd (fun x => x ^ m) c r := by
          simp only [fEven, fOdd, pow_succ]; ring
        have hfo : fOdd (fun x => x ^ (m + 1)) c r =
            r * fEven (fun x => x ^ m) c r + c * fOdd (fun x => x ^ m) c r := by
          simp only [fEven, fOdd, pow_succ]; ring
        have h1 : ((fEven (fun x => x ^ m) c r : ℂ) * (c : ℂ) +
            ((fOdd (fun x => x ^ m) c r / r : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)) =
            (fEven (fun x => x ^ (m + 1)) c r : ℂ) := by
          rw [hfe]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr0]
        have h2 : ((fEven (fun x => x ^ m) c r : ℂ) +
            ((fOdd (fun x => x ^ m) c r / r : ℝ) : ℂ) * (c : ℂ)) =
            ((fOdd (fun x => x ^ (m + 1)) c r / r : ℝ) : ℂ) := by
          rw [hfo]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr0]
        rw [← h1, ← h2]
        simp only [add_smul, mul_comm (c : ℂ)]; abel
  have htrJ : (((A' + B') - (c : ℂ) • 1).trace).re = 0 := by
    simp [A', B', c, Matrix.trace, Matrix.diag]; ring
  have hH_tr : (((A' + B') ^ k).trace).re = 2 * centerH := by
    rw [hH_pow k, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    split_ifs with hr0
    · simp [centerH, f, mul_comm]
    · rw [Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im, htrJ]
      simp [centerH, f]; ring
  have hH_sq : ((A' + B') ^ k - (centerH : ℂ) • 1) * ((A' + B') ^ k - (centerH : ℂ) • 1) =
      (radSqH : ℂ) • 1 := by
    rw [hH_pow k]
    have hdiff : (fEven (fun x => x ^ k) c r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (if r = 0 then 0 else ((fOdd (fun x => x ^ k) c r / r : ℝ) : ℂ) • ((A' + B') - (c : ℂ) • 1)) -
        (centerH : ℂ) • 1 =
        (if r = 0 then 0 else ((fOdd f c r / r : ℝ) : ℂ) • ((A' + B') - (c : ℂ) • 1)) := by
      dsimp only [centerH, f]; abel
    rw [hdiff]
    split_ifs with hr0
    · have hfo0 : fOdd f c 0 = 0 := by simp [fOdd]
      simp [radSqH, hr0, hfo0]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hH_sub_sq, smul_smul]
      congr 1; dsimp only [radSqH]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hr0]
  have hR_eq : symmBinomialOpC A' B' k =
      ((f ((cA + α) + (cB + β)) / 2 : ℝ) : ℂ) • (Pp * Qp + Qp * Pp)
      + ((f ((cA + α) + (cB - β)) / 2 : ℝ) : ℂ) • (Pp * Qm + Qm * Pp)
      + ((f ((cA - α) + (cB + β)) / 2 : ℝ) : ℂ) • (Pm * Qp + Qp * Pm)
      + ((f ((cA - α) + (cB - β)) / 2 : ℝ) : ℂ) • (Pm * Qm + Qm * Pm) := by
    unfold symmBinomialOpC
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℂ) • (A' ^ j * B' ^ (k - j) + B' ^ (k - j) * A' ^ j) =
        ((Nat.choose k j : ℂ) * (cA + α : ℂ) ^ j * (cB + β : ℂ) ^ (k - j)) • (Pp * Qp + Qp * Pp)
        + ((Nat.choose k j : ℂ) * (cA + α : ℂ) ^ j * (cB - β : ℂ) ^ (k - j)) • (Pp * Qm + Qm * Pp)
        + ((Nat.choose k j : ℂ) * (cA - α : ℂ) ^ j * (cB + β : ℂ) ^ (k - j)) • (Pm * Qp + Qp * Pm)
        + ((Nat.choose k j : ℂ) * (cA - α : ℂ) ^ j * (cB - β : ℂ) ^ (k - j)) • (Pm * Qm + Qm * Pm) := by
      intro j _
      rw [hA_pow j, hB_pow (k - j)]
      have hexp : ∀ (x1 x2 y1 y2 : ℂ) (P1 P2 Q1 Q2 : Matrix (Fin 2) (Fin 2) ℂ),
          (x1 • P1 + x2 • P2) * (y1 • Q1 + y2 • Q2) + (y1 • Q1 + y2 • Q2) * (x1 • P1 + x2 • P2) =
            (x1 * y1) • (P1 * Q1 + Q1 * P1) + (x1 * y2) • (P1 * Q2 + Q2 * P1) +
            (x2 * y1) • (P2 * Q1 + Q1 * P2) + (x2 * y2) • (P2 * Q2 + Q2 * P2) := by
        intro x1 x2 y1 y2 P1 P2 Q1 Q2
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          smul_add, mul_comm y1, mul_comm y2]; abel
      rw [hexp, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul,
      ← Finset.sum_smul, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have hbin : ∀ u v : ℝ,
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (u : ℂ) ^ j * (v : ℂ) ^ (k - j) =
          ((f (u + v) : ℝ) : ℂ) := fun u v => by
      dsimp only [f]
      rw [add_pow u v k, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    simp_rw [← Complex.ofReal_add, ← Complex.ofReal_sub, hbin]
    have hhalf : ∀ x : ℝ, (1 / 2 : ℂ) * (x : ℂ) = ((x / 2 : ℝ) : ℂ) := fun x => by push_cast; ring
    simp_rw [hhalf]
  have hreal := qubit_operator_lift_trace_and_bloch_norm f cA cB α β cosθ sinθ hcs
  dsimp only at hreal
  set RfR : Matrix (Fin 2) (Fin 2) ℝ :=
    (f ((cA + α) + (cB + β)) / 2) •
        ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * ((1 / 2 : ℝ) • !![1 + cosθ, sinθ; sinθ, 1 - cosθ]) +
         ((1 / 2 : ℝ) • !![1 + cosθ, sinθ; sinθ, 1 - cosθ]) * !![1, 0; 0, 0])
    + (f ((cA + α) + (cB - β)) / 2) •
        ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * ((1 / 2 : ℝ) • !![1 - cosθ, -sinθ; -sinθ, 1 + cosθ]) +
         ((1 / 2 : ℝ) • !![1 - cosθ, -sinθ; -sinθ, 1 + cosθ]) * !![1, 0; 0, 0])
    + (f ((cA - α) + (cB + β)) / 2) •
        ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * ((1 / 2 : ℝ) • !![1 + cosθ, sinθ; sinθ, 1 - cosθ]) +
         ((1 / 2 : ℝ) • !![1 + cosθ, sinθ; sinθ, 1 - cosθ]) * !![0, 0; 0, 1])
    + (f ((cA - α) + (cB - β)) / 2) •
        ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * ((1 / 2 : ℝ) • !![1 - cosθ, -sinθ; -sinθ, 1 + cosθ]) +
         ((1 / 2 : ℝ) • !![1 - cosθ, -sinθ; -sinθ, 1 + cosθ]) * !![0, 0; 0, 1])
  have hR_map : symmBinomialOpC A' B' k = RfR.map Complex.ofRealHom := by
    rw [hR_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [RfR, Pp, Pm, Qp, Qm]
  have hR_tr : ((symmBinomialOpC A' B' k).trace).re = 2 * centerR := by
    rw [hR_map]
    have hmap_tr : (RfR.map Complex.ofRealHom).trace = (RfR.trace : ℂ) := by
      simp [Matrix.trace, Matrix.diag]
    rw [hmap_tr, Complex.ofReal_re]
    exact hreal.1
  have hR_sq : (symmBinomialOpC A' B' k - (centerR : ℂ) • 1) *
      (symmBinomialOpC A' B' k - (centerR : ℂ) • 1) = (radSqR : ℂ) • 1 := by
    rw [hR_map]
    have hsub : RfR.map Complex.ofRealHom - (centerR : ℂ) • 1 =
        (RfR - centerR • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsub, ← Matrix.map_mul, hreal.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [radSqR, p, q, c]
  exact ⟨hH_tr, hH_sq, hR_tr, hR_sq⟩

private lemma zhang_conj55_d2_even_matrix_aux {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n : ℕ)
    (hH : ((A + B) ^ (2 * n)).IsHermitian)
    (hR : (symmBinomialOpC A B (2 * n)).IsHermitian) :
    weakMaj2 hH hR := by
  obtain ⟨U, cA, cB, α, β, cosθ, sinθ, _, _, hcs, hAU, hBU⟩ := exists_unitary_bloch_plane hA hB
  let A' : Matrix (Fin 2) (Fin 2) ℂ := !![(cA + α : ℂ), 0; 0, (cA - α : ℂ)]
  let B' : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(cB + β * cosθ : ℂ), (β * sinθ : ℂ); (β * sinθ : ℂ), (cB - β * cosθ : ℂ)]
  have hH_conj : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ (2 * n) * (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (A' + B') ^ (2 * n) := by
    have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Unitary.mul_star_self_of_mem U.2
    have hUsU : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Unitary.star_mul_self_of_mem U.2
    have hsum : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ) = A' + B' := by
      rw [Matrix.mul_add, Matrix.add_mul, hAU, hBU]
    rw [← hsum]
    have hpow : ∀ m : ℕ, (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ)) ^ m =
        star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ m * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro m; induction m with
      | zero => simp [hUsU]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]
        calc star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ m * (U : Matrix (Fin 2) (Fin 2) ℂ) *
              (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ))
            = star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ m *
              ((U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ)) *
              (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    exact (hpow (2 * n)).symm
  have hR_conj : star (U : Matrix (Fin 2) (Fin 2) ℂ) * symmBinomialOpC A B (2 * n) * (U : Matrix (Fin 2) (Fin 2) ℂ) =
      symmBinomialOpC A' B' (2 * n) := by
    dsimp only [A', B']; rw [← hAU, ← hBU]; exact (symmBinomialOpC_unitary_conj U A B (2 * n)).symm
  have hHU_h : (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ (2 * n) * (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have hRU_h : (star (U : Matrix (Fin 2) (Fin 2) ℂ) * symmBinomialOpC A B (2 * n) * (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.eq, Matrix.mul_assoc]
  have hevH := eigenvalues₀_2x2_unitary_conj U hH hHU_h
  have hevR := eigenvalues₀_2x2_unitary_conj U hR hRU_h
  have hbl := bloch_plane_pow_and_symmBinomialOpC cA cB α β cosθ sinθ hcs (2 * n)
  dsimp only at hbl
  have hp : 0 ≤ (1 + cosθ) / 2 := by nlinarith [sq_nonneg sinθ, sq_nonneg cosθ]
  have hq : 0 ≤ (1 - cosθ) / 2 := by nlinarith [sq_nonneg sinθ, sq_nonneg cosθ]
  have hpq : (1 + cosθ) / 2 + (1 - cosθ) / 2 = 1 := by ring
  have hradR_nn : 0 ≤ (1 + cosθ) / 2 * fOdd (fun x => x ^ (2 * n)) (cA + cB) (α + β) ^ 2 +
      (1 - cosθ) / 2 * fOdd (fun x => x ^ (2 * n)) (cA + cB) (α - β) ^ 2 :=
    add_nonneg (mul_nonneg hp (sq_nonneg _)) (mul_nonneg hq (sq_nonneg _))
  have hH_ev := eigenvalues₀_2x2_of_center_rad hHU_h (sq_nonneg _) (by rw [hH_conj]; exact hbl.1)
    (by rw [hH_conj]; exact hbl.2.1)
  have hR_ev := eigenvalues₀_2x2_of_center_rad hRU_h hradR_nn
    (by rw [hR_conj]; exact hbl.2.2.1) (by rw [hR_conj]; exact hbl.2.2.2)
  have hscalar := zhang_conj55_d2_even_all_k n (cA + cB) α β ((1 + cosθ) / 2) ((1 - cosθ) / 2) hp hq hpq
  dsimp only at hscalar
  rw [Real.sqrt_sq_eq_abs] at hH_ev
  unfold weakMaj2
  constructor <;> linarith [hevH.1, hevH.2, hevR.1, hevR.2, hH_ev.1, hH_ev.2, hR_ev.1, hR_ev.2,
    hscalar.1, hscalar.2]

/-- **Theorem 1(i) (Matrix-Level Resolution of Zhang Conj. 5.5 at `d = 2`, Even `k = 2n`):**
Proves Hermiticity of `(A + B)^{2n}` and `R_{2n}(A, B)` and unconditional weak majorization
`(A + B)^{2n} ≺_w R_{2n}(A, B)` for every `n : ℕ`. -/
theorem zhang_conj55_d2_even_matrix {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n : ℕ) :
    ∃ (hH : ((A + B) ^ (2 * n)).IsHermitian)
      (hR : (symmBinomialOpC A B (2 * n)).IsHermitian),
      weakMaj2 hH hR :=
  ⟨(hA.add hB).pow (2 * n), symmBinomialOpC_isHermitian hA hB (2 * n),
    zhang_conj55_d2_even_matrix_aux hA hB n _ _⟩

/-- **Table B (All-`n` Nonnegative-Trace Odd-Degree Sufficiency, `n : ℕ`, Including `k = 1, 3`):**
For EVERY Hermitian pair `A, B : Matrix (Fin 2) (Fin 2) ℂ` with `0 ≤ Re tr(A + B)` and
EVERY `n : ℕ`, `(A + B)^{2n+1} ≺_w R_{2n+1}(A, B)` (formalized for completeness; excluded from
`Statement.lean` and `comparator.json` in favor of the full `iff` theorem
`zhang_conj55_d2_odd_iff_matrix`). -/
theorem zhang_conj55_d2_odd_nonneg_trace_matrix {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (htr : 0 ≤ ((A + B).trace).re) (n : ℕ) :
    ∃ (hH : ((A + B) ^ (2 * n + 1)).IsHermitian)
      (hR : (symmBinomialOpC A B (2 * n + 1)).IsHermitian),
      weakMaj2 hH hR := by
  refine ⟨(hA.add hB).pow (2 * n + 1), symmBinomialOpC_isHermitian hA hB (2 * n + 1), ?_⟩
  obtain ⟨U, cA, cB, α, β, cosθ, sinθ, _, _, hcs, hAU, hBU⟩ := exists_unitary_bloch_plane hA hB
  let A' : Matrix (Fin 2) (Fin 2) ℂ := !![(cA + α : ℂ), 0; 0, (cA - α : ℂ)]
  let B' : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(cB + β * cosθ : ℂ), (β * sinθ : ℂ); (β * sinθ : ℂ), (cB - β * cosθ : ℂ)]
  have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem U.2
  have hUsU : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.2
  have htrAB : ((A + B).trace).re = 2 * (cA + cB) := by
    have h1 : (A + B).trace = (A' + B').trace := by
      dsimp only [A', B']
      rw [← hAU, ← hBU, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [h1]; simp [A', B', Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  have hH_conj : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ (2 * n + 1) * (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (A' + B') ^ (2 * n + 1) := by
    have hsum : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ) = A' + B' := by
      rw [Matrix.mul_add, Matrix.add_mul, hAU, hBU]
    rw [← hsum]
    have hpow : ∀ m : ℕ, (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ)) ^ m =
        star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ m * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro m; induction m with
      | zero => simp [hUsU]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]
        calc star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ m * (U : Matrix (Fin 2) (Fin 2) ℂ) *
              (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ))
            = star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ m *
              ((U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ)) *
              (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    exact (hpow (2 * n + 1)).symm
  have hR_conj : star (U : Matrix (Fin 2) (Fin 2) ℂ) * symmBinomialOpC A B (2 * n + 1) * (U : Matrix (Fin 2) (Fin 2) ℂ) =
      symmBinomialOpC A' B' (2 * n + 1) := by
    dsimp only [A', B']; rw [← hAU, ← hBU]; exact (symmBinomialOpC_unitary_conj U A B (2 * n + 1)).symm
  have hH : ((A + B) ^ (2 * n + 1)).IsHermitian := (hA.add hB).pow (2 * n + 1)
  have hR : (symmBinomialOpC A B (2 * n + 1)).IsHermitian := symmBinomialOpC_isHermitian hA hB (2 * n + 1)
  have hHU_h : (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ (2 * n + 1) * (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have hRU_h : (star (U : Matrix (Fin 2) (Fin 2) ℂ) * symmBinomialOpC A B (2 * n + 1) * (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.eq, Matrix.mul_assoc]
  have hevH := eigenvalues₀_2x2_unitary_conj U hH hHU_h
  have hevR := eigenvalues₀_2x2_unitary_conj U hR hRU_h
  have hbl := bloch_plane_pow_and_symmBinomialOpC cA cB α β cosθ sinθ hcs (2 * n + 1)
  dsimp only at hbl
  have hp : 0 ≤ (1 + cosθ) / 2 := by nlinarith [sq_nonneg sinθ, sq_nonneg cosθ]
  have hq : 0 ≤ (1 - cosθ) / 2 := by nlinarith [sq_nonneg sinθ, sq_nonneg cosθ]
  have hpq : (1 + cosθ) / 2 + (1 - cosθ) / 2 = 1 := by ring
  have hradR_nn : 0 ≤ (1 + cosθ) / 2 * fOdd (fun x => x ^ (2 * n + 1)) (cA + cB) (α + β) ^ 2 +
      (1 - cosθ) / 2 * fOdd (fun x => x ^ (2 * n + 1)) (cA + cB) (α - β) ^ 2 :=
    add_nonneg (mul_nonneg hp (sq_nonneg _)) (mul_nonneg hq (sq_nonneg _))
  have hH_ev := eigenvalues₀_2x2_of_center_rad hHU_h (sq_nonneg _) (by rw [hH_conj]; exact hbl.1)
    (by rw [hH_conj]; exact hbl.2.1)
  have hR_ev := eigenvalues₀_2x2_of_center_rad hRU_h hradR_nn
    (by rw [hR_conj]; exact hbl.2.2.1) (by rw [hR_conj]; exact hbl.2.2.2)
  have hc_nn : 0 ≤ cA + cB := by linarith [htrAB]
  have hok := zhang_conj55_d2_odd_nonneg_trace n hc_nn α β ((1 + cosθ) / 2) ((1 - cosθ) / 2) hp hq hpq
  dsimp only at hok
  rw [Real.sqrt_sq_eq_abs] at hH_ev
  unfold weakMaj2
  constructor <;> linarith [hevH.1, hevH.2, hevR.1, hevR.2, hH_ev.1, hH_ev.2, hR_ev.1, hR_ev.2,
    hok.1, hok.2]

private lemma zhang_conj55_d2_odd_iff_matrix_aux {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hnc : A * B ≠ B * A)
    {n : ℕ} (hn : 2 ≤ n)
    (hH : ((A + B) ^ (2 * n + 1)).IsHermitian)
    (hR : (symmBinomialOpC A B (2 * n + 1)).IsHermitian) :
    (weakMaj2 hH hR ↔ 0 ≤ ((A + B).trace).re) ∧
      (((A + B).trace).re < 0 →
        ((symmBinomialOpC A B (2 * n + 1)).trace).re < (((A + B) ^ (2 * n + 1)).trace).re) := by
  obtain ⟨U, cA, cB, α, β, cosθ, sinθ, hα, hβ, hcs, hAU, hBU⟩ := exists_unitary_bloch_plane hA hB
  let A' : Matrix (Fin 2) (Fin 2) ℂ := !![(cA + α : ℂ), 0; 0, (cA - α : ℂ)]
  let B' : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(cB + β * cosθ : ℂ), (β * sinθ : ℂ); (β * sinθ : ℂ), (cB - β * cosθ : ℂ)]
  have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem U.2
  have hUsU : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.2
  have htrAB : ((A + B).trace).re = 2 * (cA + cB) := by
    have h1 : (A + B).trace = (A' + B').trace := by
      dsimp only [A', B']
      rw [← hAU, ← hBU, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [h1]; simp [A', B', Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  have hnc' : A' * B' ≠ B' * A' := by
    intro hcomm
    apply hnc
    have h1 : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A * B) * (U : Matrix (Fin 2) (Fin 2) ℂ) = A' * B' := by
      dsimp only [A', B']; rw [← hAU, ← hBU]
      calc star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A * B) * (U : Matrix (Fin 2) (Fin 2) ℂ)
          = star (U : Matrix (Fin 2) (Fin 2) ℂ) * A * ((U : Matrix (Fin 2) (Fin 2) ℂ) *
              star (U : Matrix (Fin 2) (Fin 2) ℂ)) * B * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have h2 : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (B * A) * (U : Matrix (Fin 2) (Fin 2) ℂ) = B' * A' := by
      dsimp only [A', B']; rw [← hAU, ← hBU]
      calc star (U : Matrix (Fin 2) (Fin 2) ℂ) * (B * A) * (U : Matrix (Fin 2) (Fin 2) ℂ)
          = star (U : Matrix (Fin 2) (Fin 2) ℂ) * B * ((U : Matrix (Fin 2) (Fin 2) ℂ) *
              star (U : Matrix (Fin 2) (Fin 2) ℂ)) * A * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have h3 : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A * B) * (U : Matrix (Fin 2) (Fin 2) ℂ) =
        star (U : Matrix (Fin 2) (Fin 2) ℂ) * (B * A) * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [h1, h2, hcomm]
    have hrecon : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        (U : Matrix (Fin 2) (Fin 2) ℂ) *
          (star (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ)) *
          star (U : Matrix (Fin 2) (Fin 2) ℂ) = M := fun M => by
      calc (U : Matrix (Fin 2) (Fin 2) ℂ) *
            (star (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ)) *
            star (U : Matrix (Fin 2) (Fin 2) ℂ)
          = ((U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ)) * M *
            ((U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = M := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    calc A * B = _ := (hrecon (A * B)).symm
      _ = _ := by rw [h3]
      _ = B * A := hrecon (B * A)
  have hprod_ne : α * β * sinθ ≠ 0 := by
    intro h0
    apply hnc'
    have h0' : (α : ℂ) * (β : ℂ) * (sinθ : ℂ) = 0 := by exact_mod_cast h0
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [A', B', Matrix.mul_apply, Fin.sum_univ_two];
        first | (ring; done) | linear_combination 2 * h0' | linear_combination -2 * h0')
  have hα_pos : 0 < α := lt_of_le_of_ne hα fun h => hprod_ne (by simp [← h])
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ fun h => hprod_ne (by simp [← h])
  have hsin_ne : sinθ ≠ 0 := fun h => hprod_ne (by simp [h])
  have hp_pos : 0 < (1 + cosθ) / 2 := by nlinarith [sq_pos_of_ne_zero hsin_ne, hcs]
  have hq_pos : 0 < (1 - cosθ) / 2 := by nlinarith [sq_pos_of_ne_zero hsin_ne, hcs]
  have hpq : (1 + cosθ) / 2 + (1 - cosθ) / 2 = 1 := by ring
  have hH_conj : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ (2 * n + 1) * (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (A' + B') ^ (2 * n + 1) := by
    have hsum : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ) = A' + B' := by
      rw [Matrix.mul_add, Matrix.add_mul, hAU, hBU]
    rw [← hsum]
    have hpow : ∀ m : ℕ, (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ)) ^ m =
        star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ m * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro m; induction m with
      | zero => simp [hUsU]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]
        calc star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ m * (U : Matrix (Fin 2) (Fin 2) ℂ) *
              (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ))
            = star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ m *
              ((U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ)) *
              (A + B) * (U : Matrix (Fin 2) (Fin 2) ℂ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    exact (hpow (2 * n + 1)).symm
  have hR_conj : star (U : Matrix (Fin 2) (Fin 2) ℂ) * symmBinomialOpC A B (2 * n + 1) * (U : Matrix (Fin 2) (Fin 2) ℂ) =
      symmBinomialOpC A' B' (2 * n + 1) := by
    dsimp only [A', B']; rw [← hAU, ← hBU]; exact (symmBinomialOpC_unitary_conj U A B (2 * n + 1)).symm
  have hHU_h : (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (A + B) ^ (2 * n + 1) * (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have hRU_h : (star (U : Matrix (Fin 2) (Fin 2) ℂ) * symmBinomialOpC A B (2 * n + 1) * (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.eq, Matrix.mul_assoc]
  have hevH := eigenvalues₀_2x2_unitary_conj U hH hHU_h
  have hevR := eigenvalues₀_2x2_unitary_conj U hR hRU_h
  have hbl := bloch_plane_pow_and_symmBinomialOpC cA cB α β cosθ sinθ hcs (2 * n + 1)
  dsimp only at hbl
  have hradR_nn : 0 ≤ (1 + cosθ) / 2 * fOdd (fun x => x ^ (2 * n + 1)) (cA + cB) (α + β) ^ 2 +
      (1 - cosθ) / 2 * fOdd (fun x => x ^ (2 * n + 1)) (cA + cB) (α - β) ^ 2 :=
    add_nonneg (mul_nonneg hp_pos.le (sq_nonneg _)) (mul_nonneg hq_pos.le (sq_nonneg _))
  have hH_ev := eigenvalues₀_2x2_of_center_rad hHU_h (sq_nonneg _) (by rw [hH_conj]; exact hbl.1)
    (by rw [hH_conj]; exact hbl.2.1)
  have hR_ev := eigenvalues₀_2x2_of_center_rad hRU_h hradR_nn
    (by rw [hR_conj]; exact hbl.2.2.1) (by rw [hR_conj]; exact hbl.2.2.2)
  rw [Real.sqrt_sq_eq_abs] at hH_ev
  have htr_H_eq : (((A + B) ^ (2 * n + 1)).trace).re =
      (((A' + B') ^ (2 * n + 1)).trace).re := by
    rw [← hH_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have htr_R_eq : ((symmBinomialOpC A B (2 * n + 1)).trace).re =
      ((symmBinomialOpC A' B' (2 * n + 1)).trace).re := by
    rw [← hR_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hwm
    by_contra hlt
    have hc_neg : cA + cB < 0 := by linarith [htrAB]
    have hfail := zhang_conj55_d2_odd_neg_trace_strict_fail hn hc_neg hα_pos hβ_pos hp_pos hq_pos hpq
    dsimp only at hfail
    linarith [hwm.2, hevH.1, hevH.2, hevR.1, hevR.2, hH_ev.2, hR_ev.2]
  · intro htr_nn
    have hc_nn : 0 ≤ cA + cB := by linarith [htrAB]
    have hok := zhang_conj55_d2_odd_nonneg_trace n hc_nn α β ((1 + cosθ) / 2) ((1 - cosθ) / 2)
      hp_pos.le hq_pos.le hpq
    dsimp only at hok
    unfold weakMaj2
    constructor <;> linarith [hevH.1, hevH.2, hevR.1, hevR.2, hH_ev.1, hH_ev.2, hR_ev.1, hR_ev.2,
      hok.1, hok.2]
  · intro htr_neg
    have hc_neg : cA + cB < 0 := by linarith [htrAB]
    have hfail := zhang_conj55_d2_odd_neg_trace_strict_fail hn hc_neg hα_pos hβ_pos hp_pos hq_pos hpq
    dsimp only at hfail
    linarith [htr_H_eq, htr_R_eq, hbl.1, hbl.2.2.1, hfail]

/-- **Theorem 1(ii) (Complete Resolution of Zhang Conj. 5.5 at `d = 2`, Odd `k = 2n + 1 ≥ 5`):**
For EVERY non-commuting Hermitian pair `A, B : Matrix (Fin 2) (Fin 2) ℂ` and `n ≥ 2`,
proves Hermiticity of `(A + B)^{2n+1}` and `R_{2n+1}(A, B)`, certifies
`(A + B)^{2n+1} ≺_w R_{2n+1}(A, B) ↔ 0 ≤ Re tr(A + B)`, and certifies strict trace failure
whenever `Re tr(A + B) < 0`. -/
theorem zhang_conj55_d2_odd_iff_matrix {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hnc : A * B ≠ B * A)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (hH : ((A + B) ^ (2 * n + 1)).IsHermitian)
      (hR : (symmBinomialOpC A B (2 * n + 1)).IsHermitian),
      (weakMaj2 hH hR ↔ 0 ≤ ((A + B).trace).re) ∧
      (((A + B).trace).re < 0 →
        ((symmBinomialOpC A B (2 * n + 1)).trace).re < (((A + B) ^ (2 * n + 1)).trace).re) :=
  ⟨(hA.add hB).pow (2 * n + 1), symmBinomialOpC_isHermitian hA hB (2 * n + 1),
    zhang_conj55_d2_odd_iff_matrix_aux hA hB hnc hn _ _⟩

/-- Embed a `1 × 1` scalar and `2 × 2` matrix as a `3 × 3` block-diagonal matrix. -/
private def block12 (a : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a, 0, 0; 0, M 0 0, M 0 1; 0, M 1 0, M 1 1]

private lemma block12_add (a b : ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    block12 a M + block12 b N = block12 (a + b) (M + N) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block12]

private lemma block12_mul (a b : ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    block12 a M * block12 b N = block12 (a * b) (M * N) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [block12, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma block12_smul (c a : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    c • block12 a M = block12 (c * a) (c • M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block12]

private lemma block12_one : block12 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block12]

private lemma block12_pow (a : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    block12 a M ^ k = block12 (a ^ k) (M ^ k) := by
  induction k with
  | zero => simp [block12_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, block12_mul]

private lemma block12_trace (a : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (block12 a M).trace = a + M.trace := by
  simp [block12, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

private lemma block12_sum {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (M : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i ∈ s, block12 (a i) (M i) = block12 (∑ i ∈ s, a i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [block12]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih, block12_add]

private lemma block12_symmBinomialOpC (a b : ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    symmBinomialOpC (block12 a M) (block12 b N) k =
      block12 ((a + b) ^ k) (symmBinomialOpC M N k) := by
  unfold symmBinomialOpC
  have hterm : ∀ p ∈ Finset.range (k + 1),
      ((Nat.choose k p : ℕ) : ℂ) •
        (block12 a M ^ p * block12 b N ^ (k - p) + block12 b N ^ (k - p) * block12 a M ^ p) =
      block12 ((2 : ℂ) * (a ^ p * b ^ (k - p) * (Nat.choose k p : ℂ)))
        (((Nat.choose k p : ℕ) : ℂ) • (M ^ p * N ^ (k - p) + N ^ (k - p) * M ^ p)) := by
    intro p _
    rw [block12_pow, block12_pow, block12_mul, block12_mul, block12_add, block12_smul]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm, block12_sum, block12_smul]
  congr 1
  rw [← Finset.mul_sum, ← mul_assoc]
  norm_num
  exact (add_pow a b k).symm

/-- **Table B / Remark 3 (`3 × 3` Indefinite Positive-Trace Counterexample for All Odd `k ≥ 5`):**
For `A = diag(4, 0, -2)` and `B = E₂₃ + E₃₂` in `Matrix (Fin 3) (Fin 3) ℂ`:
1. `A` and `B` are Hermitian with `Re tr(A + B) = 2 > 0`;
2. For EVERY `n ≥ 2` (every odd degree `2n + 1 ≥ 5`),
   `Re tr(R_{2n+1}(A, B)) < Re tr((A + B)^{2n+1})`;
3. At `k = 5`, the exact trace gap is `Re tr(R_5(A, B) - (A + B)^5) = -40`.
(Supporting remark formalized for completeness; excluded from `Statement.lean` and `comparator.json`.) -/
theorem zhang_conj55_d3_pos_trace_odd_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![4, 0, 0; 0, 0, 0; 0, 0, -2]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 0, 1, 0]
    A.IsHermitian ∧ B.IsHermitian ∧ ((A + B).trace).re = 2 ∧
      (∀ n : ℕ, 2 ≤ n →
        ((symmBinomialOpC A B (2 * n + 1)).trace).re < (((A + B) ^ (2 * n + 1)).trace).re) ∧
      ((symmBinomialOpC A B 5 - (A + B) ^ 5).trace).re = -40 := by
  intro A B
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, -2]
  let B2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hA_blk : A = block12 4 A2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, A2, block12]
  have hB_blk : B = block12 0 B2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, B2, block12]
  have hAh : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.conjTranspose_apply]
  have hBh : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.conjTranspose_apply]
  have htr2 : ((A + B).trace).re = 2 := by
    simp [A, B, Matrix.trace, Matrix.diag, Fin.sum_univ_three]; norm_num
  have htr_diff : ∀ k : ℕ,
      ((symmBinomialOpC A B k).trace).re - (((A + B) ^ k).trace).re =
        ((symmBinomialOpC A2 B2 k).trace).re - (((A2 + B2) ^ k).trace).re := by
    intro k
    rw [hA_blk, hB_blk, block12_symmBinomialOpC, block12_add, block12_pow,
      block12_trace, block12_trace, Complex.add_re, Complex.add_re]
    ring
  have hA2_eq : A2 = !![((-1 : ℝ) + (1 : ℝ) : ℂ), 0; 0, ((-1 : ℝ) - (1 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A2]
    norm_num
  have hB2_eq : B2 = !![((0 : ℝ) + (1 : ℝ) * (0 : ℝ) : ℂ), ((1 : ℝ) * (1 : ℝ) : ℂ);
      ((1 : ℝ) * (1 : ℝ) : ℂ), ((0 : ℝ) - (1 : ℝ) * (0 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B2]
  have hodd_all : ∀ n : ℕ, 2 ≤ n →
      ((symmBinomialOpC A B (2 * n + 1)).trace).re < (((A + B) ^ (2 * n + 1)).trace).re := by
    intro n hn
    have hbl := bloch_plane_pow_and_symmBinomialOpC (-1) 0 1 1 0 1 (by norm_num) (2 * n + 1)
    dsimp only at hbl
    have hHtr : (((A2 + B2) ^ (2 * n + 1)).trace).re =
        2 * fEven (fun x => x ^ (2 * n + 1)) (-1 + 0)
          (Real.sqrt ((1 + 0) / 2 * (1 + 1) ^ 2 + (1 - 0) / 2 * (1 - 1) ^ 2)) := by
      rw [hA2_eq, hB2_eq]; exact hbl.1
    have hRtr : ((symmBinomialOpC A2 B2 (2 * n + 1)).trace).re =
        2 * ((1 + 0) / 2 * fEven (fun x => x ^ (2 * n + 1)) (-1 + 0) (1 + 1) +
          (1 - 0) / 2 * fEven (fun x => x ^ (2 * n + 1)) (-1 + 0) (1 - 1)) := by
      rw [hA2_eq, hB2_eq]; exact hbl.2.2.1
    have hfail := zhang_conj55_d2_odd_neg_trace_strict_fail hn
      (c := -1 + 0) (α := 1) (β := 1) (p := (1 + 0) / 2) (q := (1 - 0) / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at hfail
    linarith [htr_diff (2 * n + 1), hHtr, hRtr, hfail]
  have hk5 : ((symmBinomialOpC A B 5 - (A + B) ^ 5).trace).re = -40 := by
    rw [Matrix.trace_sub, Complex.sub_re, htr_diff 5]
    have hbl5 := bloch_plane_pow_and_symmBinomialOpC (-1) 0 1 1 0 1 (by norm_num) 5
    dsimp only at hbl5
    have hH5 : (((A2 + B2) ^ 5).trace).re =
        2 * fEven (fun x => x ^ 5) (-1 + 0)
          (Real.sqrt ((1 + 0) / 2 * (1 + 1) ^ 2 + (1 - 0) / 2 * (1 - 1) ^ 2)) := by
      rw [hA2_eq, hB2_eq]; exact hbl5.1
    have hR5 : ((symmBinomialOpC A2 B2 5).trace).re =
        2 * ((1 + 0) / 2 * fEven (fun x => x ^ 5) (-1 + 0) (1 + 1) +
          (1 - 0) / 2 * fEven (fun x => x ^ 5) (-1 + 0) (1 - 1)) := by
      rw [hA2_eq, hB2_eq]; exact hbl5.2.2.1
    have hs2 : Real.sqrt ((1 + 0) / 2 * (1 + 1) ^ 2 + (1 - 0) / 2 * (1 - 1) ^ 2) ^ 2 = 2 := by
      have harg : (1 + 0 : ℝ) / 2 * (1 + 1) ^ 2 + (1 - 0) / 2 * (1 - 1) ^ 2 = 2 := by norm_num
      rw [harg, Real.sq_sqrt (by norm_num)]
    rw [hH5, hR5]
    simp only [fEven]
    have hexp : ∀ r : ℝ, ((-1 + 0 + r) ^ 5 + (-1 + 0 - r) ^ 5) / 2 = -1 - 10 * r ^ 2 - 5 * (r ^ 2) ^ 2 := by
      intro r; ring
    simp_rw [hexp]
    rw [hs2]
    norm_num
  exact ⟨hAh, hBh, htr2, hodd_all, hk5⟩

/-- **Table B / Example 4 (Matrix-Level `f⁽⁴⁾ > 0` Separation of Kumar–Meka Thm. 9 from Weak Majorization):**
For `f(x) = x³ - 10x + (1/100) x⁴` (`f⁽⁴⁾ = 6/25 > 0`) on raw `A = !![1, 0; 0, -1]`,
`B = !![0, 1; 1, 0]`, the matrix trace inequality holds (`Re tr(f(A + B)) < Re tr(R_f(A, B))`),
yet the top eigenvalue strictly violates weak majorization (`λ_0(R_f(A, B)) < λ_0(f(A + B))`).
(Supporting example formalized for completeness; excluded from `Statement.lean` and `comparator.json`.) -/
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
  intro A B fH Rf
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  have hAB : (A + B).IsHermitian := hA.add hB
  have hfH : fH.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [fH]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, Matrix.conjTranspose_pow, hAB.eq]
    simp
  have hRf : Rf.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [Rf]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, (symmBinomialOpC_isHermitian hA hB 3).eq,
      (symmBinomialOpC_isHermitian hA hB 1).eq, (symmBinomialOpC_isHermitian hA hB 4).eq]
    simp
  have hH2 : (A + B) * (A + B) = (2 : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hH3 : (A + B) ^ 3 = (2 : ℂ) • (A + B) := by
    rw [pow_succ, pow_two, hH2, Matrix.smul_mul, Matrix.one_mul]
  have hH4 : (A + B) ^ 4 = (4 : ℂ) • 1 := by
    rw [pow_succ, hH3, Matrix.smul_mul, hH2, smul_smul]; norm_num
  have hfH_eq : fH = ((1 / 25 : ℝ) : ℂ) • 1 + ((-8 : ℝ) : ℂ) • (A + B) := by
    dsimp only [fH]; rw [hH3, hH4]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
  have hRf_eq : Rf = ((2 / 25 : ℝ) : ℂ) • 1 + ((-6 : ℝ) : ℂ) • (A + B) := by
    have hR1 : symmBinomialOpC A B 1 = A + B := by
      unfold symmBinomialOpC
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
    have hR3 : symmBinomialOpC A B 3 = (4 : ℂ) • (A + B) := by
      unfold symmBinomialOpC
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Matrix.one_mul, Matrix.mul_one]
      have hA2 : A * A = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      have hB2 : B * B = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      have hp2 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M ^ 2 = M * M := fun M => pow_two M
      have hp3 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M ^ 3 = M * M * M := fun M => by rw [pow_succ, pow_two]
      simp only [hp2, hp3, hA2, hB2, Matrix.one_mul, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Nat.choose] <;> norm_num
    have hR4 : symmBinomialOpC A B 4 = (8 : ℂ) • 1 := by
      unfold symmBinomialOpC
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Matrix.one_mul, Matrix.mul_one]
      have hA2 : A * A = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      have hB2 : B * B = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      have hp2 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M ^ 2 = M * M := fun M => pow_two M
      have hp3 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M ^ 3 = M * M * M := fun M => by rw [pow_succ, pow_two]
      have hp4 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M ^ 4 = (M * M) * (M * M) := fun M => by
        rw [pow_succ, pow_succ, pow_two]; simp only [Matrix.mul_assoc]
      simp only [hp2, hp3, hp4, hA2, hB2, Matrix.one_mul, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, Nat.choose] <;> norm_num
    dsimp only [Rf]; rw [hR1, hR3, hR4]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
  have hfH_tr : (fH.trace).re = 2 * (1 / 25 : ℝ) := by
    rw [hfH_eq]; simp [A, B, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  have hRf_tr : (Rf.trace).re = 2 * (2 / 25 : ℝ) := by
    rw [hRf_eq]; simp [A, B, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  have hfH_sq : (fH - ((1 / 25 : ℝ) : ℂ) • 1) * (fH - ((1 / 25 : ℝ) : ℂ) • 1) = ((128 : ℝ) : ℂ) • 1 := by
    rw [hfH_eq]
    have : ((1 / 25 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((-8 : ℝ) : ℂ) • (A + B) -
        ((1 / 25 : ℝ) : ℂ) • 1 = ((-8 : ℝ) : ℂ) • (A + B) := by abel
    rw [this, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hH2, smul_smul]
    congr 1; norm_num
  have hRf_sq : (Rf - ((2 / 25 : ℝ) : ℂ) • 1) * (Rf - ((2 / 25 : ℝ) : ℂ) • 1) = ((72 : ℝ) : ℂ) • 1 := by
    rw [hRf_eq]
    have : ((2 / 25 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((-6 : ℝ) : ℂ) • (A + B) -
        ((2 / 25 : ℝ) : ℂ) • 1 = ((-6 : ℝ) : ℂ) • (A + B) := by abel
    rw [this, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hH2, smul_smul]
    congr 1; norm_num
  have hev_fH := eigenvalues₀_2x2_of_center_rad hfH (by norm_num) hfH_tr hfH_sq
  have hev_Rf := eigenvalues₀_2x2_of_center_rad hRf (by norm_num) hRf_tr hRf_sq
  have hsqrt128_eq : Real.sqrt 128 = 8 * Real.sqrt 2 := by
    rw [show (128 : ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrt72_eq : Real.sqrt 72 = 6 * Real.sqrt 2 := by
    rw [show (72 : ℝ) = 6 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hev_fH_eq : hfH.eigenvalues₀ 0 = 1 / 25 + 8 * Real.sqrt 2 := by rw [hev_fH.1, hsqrt128_eq]
  have hev_Rf_eq : hRf.eigenvalues₀ 0 = 2 / 25 + 6 * Real.sqrt 2 := by rw [hev_Rf.1, hsqrt72_eq]
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hfH, hRf, by rw [hfH_tr]; norm_num, by rw [hRf_tr]; norm_num,
    by rw [hfH_tr, hRf_tr]; norm_num, hev_fH_eq, hev_Rf_eq, by linarith⟩

end ZhangConj55MatrixResolution

/-! ## Concrete Non-Vacuity Witnesses -/

example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    ∃ (hH : ((A + B) ^ 4).IsHermitian) (hR : (symmBinomialOpC A B 4).IsHermitian),
      weakMaj2 hH hR := by
  intro A B
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  exact zhang_conj55_d2_even_matrix hA hB 2

example :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![4, 0, 0; 0, 0, 0; 0, 0, -2]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 0, 1, 0]
    ((symmBinomialOpC A B 5).trace).re < (((A + B) ^ 5).trace).re :=
  zhang_conj55_d3_pos_trace_odd_counterexample.2.2.2.1 2 (le_refl 2)

end ZhangMajorization
