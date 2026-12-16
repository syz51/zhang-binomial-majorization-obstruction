import ZhangMajorization.QubitBlochReduction

/-!
# `3 × 3` Strictly Positive Definite Obstruction to Zhang Proposition 5.1 & Theorem 5.3

Certifies on raw complex matrices:
1. `zhang_lemma23_top_proj_nonneg`: basis-free top-eigenspace double-commutator positivity
   `0 ≤ Re tr(E [X, [X, F]])` (Zhang 2027, Lemma 2.3).
2. `tridiagonal_degenerate_top_d5_d6`: exact tridiagonal degenerate-top mechanism over `ℝ`
   giving `(R_5 - H^5)_{0,0} = -6 a² b² (h₁ - h₃)` and
   `(R_6 - H^6)_{0,0} = -2 a² b² (h₁ - h₃)(13 h₁ + 5 h₃)`.
3. `zhang_thm53_commutator_sos_nonexistence_k5_k6`: explicit `3 × 3` strictly positive definite
   simple-spectrum pair `(A, B)` obstructing Zhang's fixed-`H`-eigenprojection Ky Fan reduction
   (Proposition 5.1) and ruling out Zhang's Theorem 5.3 eq. (5.1) decomposition template at
   `k = 5` (with `F_j(H) = f_j(H)`, `f_j` nondecreasing on `ℝ`) and at `k = 6` (both with
   Zhang's even-`k` hypothesis `F_j(H) = f_j(H²)` for `f_j` nondecreasing on `[0, ∞)` and with
   `F_j(H) = g_j(H)` for `g_j` nondecreasing on `ℝ`).
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

universe u

namespace ZhangMajorization

section ZhangProp51AndThm53Obstruction

/-- **Table B / Proposition 5 (Known; Zhang 2027, Lemma 2.3; formalized for completeness):**
For any Hermitian `F, X : Matrix n n ℂ`, top eigenvalue `lam : ℝ` with `(lam • 1 - F).PosSemidef`,
and orthogonal projection `E` (`Eᴴ = E`, `E² = E`, `F * E = lam • E`):
`0 ≤ Re tr(E [X, [X, F]])` (excluded from `Statement.lean` and `comparator.json`). -/
theorem zhang_lemma23_top_proj_nonneg {n : Type u} [Fintype n] [DecidableEq n]
    {F X E : Matrix n n ℂ} (hF : F.IsHermitian) (hX : X.IsHermitian)
    (hE : E.IsHermitian) (hE2 : E * E = E) {lam : ℝ}
    (hFE : F * E = (lam : ℂ) • E) (hle : ((lam : ℂ) • 1 - F).PosSemidef) :
    0 ≤ ((E * (X * (X * F - F * X) - (X * F - F * X) * X)).trace).re := by
  have hEF : E * F = (lam : ℂ) • E := by
    have := congrArg Matrix.conjTranspose hFE
    rw [Matrix.conjTranspose_mul, hE.eq, hF.eq, Matrix.conjTranspose_smul, hE.eq] at this
    simpa using this
  have htr_id : (E * (X * (X * F - F * X) - (X * F - F * X) * X)).trace =
      (2 : ℂ) * ((X * E)ᴴ * ((lam : ℂ) • 1 - F) * (X * E)).trace := by
    have h1 : (E * (X * (X * F - F * X) - (X * F - F * X) * X)).trace =
        (E * X * X * F).trace + (E * F * X * X).trace - 2 * (E * X * F * X).trace := by
      have hexp : E * (X * (X * F - F * X) - (X * F - F * X) * X) =
          E * X * X * F - E * X * F * X - E * X * F * X + E * F * X * X := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]; ring
    have h2 : (E * X * X * F).trace = (lam : ℂ) * (E * X * X).trace := by
      calc (E * X * X * F).trace = ((E * X * X) * F).trace := rfl
        _ = (F * (E * X * X)).trace := Matrix.trace_mul_comm _ _
        _ = ((F * E) * X * X).trace := by simp only [Matrix.mul_assoc]
        _ = ((lam : ℂ) • (E * X * X)).trace := by rw [hFE, Matrix.smul_mul, Matrix.smul_mul]
        _ = (lam : ℂ) * (E * X * X).trace := by rw [Matrix.trace_smul, smul_eq_mul]
    have h3 : (E * F * X * X).trace = (lam : ℂ) * (E * X * X).trace := by
      rw [hEF, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h4 : ((X * E)ᴴ * ((lam : ℂ) • 1 - F) * (X * E)).trace =
        (lam : ℂ) * (E * X * X).trace - (E * X * F * X).trace := by
      rw [Matrix.conjTranspose_mul, hE.eq, hX.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
      have ha : (E * X * ((lam : ℂ) • 1) * (X * E)).trace = (lam : ℂ) * (E * X * X).trace := by
        calc (E * X * ((lam : ℂ) • 1) * (X * E)).trace
            = ((lam : ℂ) • ((E * X * X) * E)).trace := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = (lam : ℂ) * (E * (E * X * X)).trace := by
              rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
          _ = (lam : ℂ) * (E * X * X).trace := by
              simp only [← Matrix.mul_assoc, hE2]
      have hb : (E * X * F * (X * E)).trace = (E * X * F * X).trace := by
        calc (E * X * F * (X * E)).trace = ((E * X * F * X) * E).trace := by simp only [Matrix.mul_assoc]
          _ = (E * (E * X * F * X)).trace := Matrix.trace_mul_comm _ _
          _ = (E * X * F * X).trace := by simp only [← Matrix.mul_assoc, hE2]
      rw [ha, hb]
    rw [h1, h2, h3, h4]; ring
  rw [htr_id, Complex.mul_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  have hnn : 0 ≤ (((X * E)ᴴ * ((lam : ℂ) • 1 - F) * (X * E)).trace).re :=
    re_trace_conjTranspose_mul_posSemidef_mul_nonneg hle (X * E)
  linarith

private lemma symmBinomialOpC_five {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    let A2 := A * A; let A3 := A2 * A; let A4 := A3 * A; let A5 := A4 * A
    let B2 := B * B; let B3 := B2 * B; let B4 := B3 * B; let B5 := B4 * B
    symmBinomialOpC A B 5 =
      (1 / 2 : ℂ) • ((B5 + B5) + (5 : ℂ) • (A * B4 + B4 * A) + (10 : ℂ) • (A2 * B3 + B3 * A2)
        + (10 : ℂ) • (A3 * B2 + B2 * A3) + (5 : ℂ) • (A4 * B + B * A4) + (A5 + A5)) := by
  intro A2 A3 A4 A5 B2 B3 B4 B5
  have hp2 : ∀ M : Matrix m m ℂ, M ^ 2 = M * M := fun M => by simp [pow_succ]
  have hp3 : ∀ M : Matrix m m ℂ, M ^ 3 = M * M * M := fun M => by simp [pow_succ]
  have hp4 : ∀ M : Matrix m m ℂ, M ^ 4 = M * M * M * M := fun M => by simp [pow_succ]
  have hp5 : ∀ M : Matrix m m ℂ, M ^ 5 = M * M * M * M * M := fun M => by simp [pow_succ]
  simp only [symmBinomialOpC, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [hp2, hp3, hp4, hp5, pow_zero, pow_one, one_mul, mul_one, A2, A3, A4, A5, B2, B3, B4, B5]
  norm_num [Nat.choose]

private lemma symmBinomialOpC_six {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    let A2 := A * A; let A3 := A2 * A; let A4 := A3 * A; let A5 := A4 * A; let A6 := A5 * A
    let B2 := B * B; let B3 := B2 * B; let B4 := B3 * B; let B5 := B4 * B; let B6 := B5 * B
    symmBinomialOpC A B 6 =
      (1 / 2 : ℂ) • ((B6 + B6) + (6 : ℂ) • (A * B5 + B5 * A) + (15 : ℂ) • (A2 * B4 + B4 * A2)
        + (20 : ℂ) • (A3 * B3 + B3 * A3) + (15 : ℂ) • (A4 * B2 + B2 * A4)
        + (6 : ℂ) • (A5 * B + B * A5) + (A6 + A6)) := by
  intro A2 A3 A4 A5 A6 B2 B3 B4 B5 B6
  have hp2 : ∀ M : Matrix m m ℂ, M ^ 2 = M * M := fun M => by simp [pow_succ]
  have hp3 : ∀ M : Matrix m m ℂ, M ^ 3 = M * M * M := fun M => by simp [pow_succ]
  have hp4 : ∀ M : Matrix m m ℂ, M ^ 4 = M * M * M * M := fun M => by simp [pow_succ]
  have hp5 : ∀ M : Matrix m m ℂ, M ^ 5 = M * M * M * M * M := fun M => by simp [pow_succ]
  have hp6 : ∀ M : Matrix m m ℂ, M ^ 6 = M * M * M * M * M * M := fun M => by simp [pow_succ]
  simp only [symmBinomialOpC, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [hp2, hp3, hp4, hp5, hp6, pow_zero, pow_one, one_mul, mul_one,
    A2, A3, A4, A5, A6, B2, B3, B4, B5, B6]
  norm_num [Nat.choose]

/-- **Lemma 6 (Exact Tridiagonal Degenerate-Top Mechanism for `D_5` and `D_6`, Over `ℝ`):**
For any real parameters `h1, h3, a11, a22, a33, a, b : ℝ`, with
`H = diag(h1, h1, h3)`, `A = !![a11, a, 0; a, a22, b; 0, b, a33]`, and `B = H - A` in
`Matrix (Fin 3) (Fin 3) ℂ`:
`(R_5 - H^5)_{0,0} = -6 a² b² (h1 - h3)` and
`(R_6 - H^6)_{0,0} = -2 a² b² (h1 - h3)(13 h1 + 5 h3)`. -/
theorem tridiagonal_degenerate_top_d5_d6 (h1 h3 a11 a22 a33 a b : ℝ) :
    let H : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(h1 : ℂ), (h1 : ℂ), (h3 : ℂ)]
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      !![(a11 : ℂ), (a : ℂ), 0; (a : ℂ), (a22 : ℂ), (b : ℂ); 0, (b : ℂ), (a33 : ℂ)]
    let B : Matrix (Fin 3) (Fin 3) ℂ := H - A
    (symmBinomialOpC A B 5 - H ^ 5) 0 0 = ((-6 * a ^ 2 * b ^ 2 * (h1 - h3) : ℝ) : ℂ) ∧
      (symmBinomialOpC A B 6 - H ^ 6) 0 0 =
        ((-2 * a ^ 2 * b ^ 2 * (h1 - h3) * (13 * h1 + 5 * h3) : ℝ) : ℂ) := by
  intro H A B
  have hH5 : (H ^ 5) 0 0 = (h1 : ℂ) ^ 5 := by
    dsimp only [H]; rw [Matrix.diagonal_pow]; simp
  have hH6 : (H ^ 6) 0 0 = (h1 : ℂ) ^ 6 := by
    dsimp only [H]; rw [Matrix.diagonal_pow]; simp
  have hB : B = !![(h1 : ℂ) - a11, -a, 0; -a, (h1 : ℂ) - a22, -b; 0, -b, (h3 : ℂ) - a33] := by
    dsimp only [B, H, A]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  refine ⟨?_, ?_⟩
  · rw [Matrix.sub_apply, hH5, symmBinomialOpC_five, hB]
    dsimp only [A]
    simp
    ring
  · rw [Matrix.sub_apply, hH6, symmBinomialOpC_six, hB]
    dsimp only [A]
    simp
    ring

/-- Helper: any decomposition `∑ c_j [X, [X, diag(d_j 0, d_j 1, d_j 2)]] + ∑ W_qᴴ W_q`
with `c_j ≥ 0` and `d_j 0 ≥ d_j 1`, `d_j 0 ≥ d_j 2` has nonnegative `E_1`-trace. -/
private lemma top_proj_decomp_nonneg {X : Matrix (Fin 3) (Fin 3) ℂ} (hXh : X.IsHermitian)
    (m l : ℕ) (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
    (d0 d1 d2 : Fin m → ℝ) (hd1 : ∀ j, d1 j ≤ d0 j) (hd2 : ∀ j, d2 j ≤ d0 j)
    (W : Fin l → Matrix (Fin 3) (Fin 3) ℂ) :
    let E1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    let decomp : Matrix (Fin 3) (Fin 3) ℂ :=
      (∑ j : Fin m, (c j : ℂ) •
        let Fj : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(d0 j : ℂ), (d1 j : ℂ), (d2 j : ℂ)]
        (X * (X * Fj - Fj * X) - (X * Fj - Fj * X) * X))
      + ∑ q : Fin l, (W q)ᴴ * W q
    0 ≤ ((E1 * decomp).trace).re := by
  intro E1 decomp
  have hE1_h : E1.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [E1, Matrix.conjTranspose_apply]
  have hE1_2 : E1 * E1 = E1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E1, Matrix.mul_apply, Fin.sum_univ_three]
  dsimp only [decomp]
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  refine add_nonneg ?_ ?_
  · rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    set Fj : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(d0 j : ℂ), (d1 j : ℂ), (d2 j : ℂ)]
    have hFj_h : Fj.IsHermitian := by
      rw [Matrix.IsHermitian]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [Fj, Matrix.diagonal, Matrix.conjTranspose_apply]
    have hFjE : Fj * E1 = (d0 j : ℂ) • E1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Fj, E1, Matrix.diagonal, Matrix.mul_apply]
    have hFj_le : ((d0 j : ℂ) • 1 - Fj).PosSemidef := by
      have h1 : 0 ≤ d0 j - d1 j := sub_nonneg.mpr (hd1 j)
      have h2 : 0 ≤ d0 j - d2 j := sub_nonneg.mpr (hd2 j)
      let Dsqrt : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.diagonal ![0, (Real.sqrt (d0 j - d1 j) : ℂ), (Real.sqrt (d0 j - d2 j) : ℂ)]
      have hfac : (d0 j : ℂ) • 1 - Fj = Dsqrtᴴ * Dsqrt := by
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [Fj, Matrix.diagonal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1,
            Real.mul_self_sqrt h2]
      rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self Dsqrt
    have hlem := zhang_lemma23_top_proj_nonneg hFj_h hXh hE1_h hE1_2 hFjE hFj_le
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hc j) hlem
  · rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun q _ => ?_
    have htr : (E1 * ((W q)ᴴ * W q)).trace = ((W q * E1)ᴴ * (W q * E1)).trace := by
      rw [Matrix.conjTranspose_mul, hE1_h.eq]
      calc (E1 * ((W q)ᴴ * W q)).trace = (E1 * (E1 * (W q)ᴴ * W q)).trace := by
            simp only [← Matrix.mul_assoc, hE1_2]
        _ = (E1 * (W q)ᴴ * W q * E1).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [htr]
    exact frobSq_nonneg (W q * E1)

/-- **Theorem 2 (`3 × 3` SPD Obstruction to Zhang Prop. 5.1 & Thm. 5.3 eq. (5.1) at `k = 5, 6`):**
For `A = !![3, 1, 0; 1, 3, 1; 0, 1, 1]` and `B = !![3, -1, 0; -1, 149/50, -1; 0, -1, 1]` in
`Matrix (Fin 3) (Fin 3) ℂ`:
1. `A.PosDef` and `B.PosDef` (strictly positive definite in Mathlib's `Matrix.PosDef`);
2. `H = A + B = Matrix.diagonal ![6, 299/50, 2]` with unique top spectral projection
   `E1 = !![1, 0, 0; 0, 0, 0; 0, 0, 0]`;
3. **Obstruction of Zhang Proposition 5.1:**
   `Re tr(E1 * (R_5 - H^5)) = -145562 / 15625 < 0` and
   `Re tr(E1 * (R_6 - H^6)) = -649928561 / 1250000 < 0`;
4. **Nonexistence of Zhang Theorem 5.3 eq. (5.1) decompositions:**
   - At `k = 5` (odd): no finite sum `∑ c_j [X, [X, f_j(H)]] + ∑ W_qᴴ W_q` with `c_j ≥ 0` and
     `f_j : ℝ → ℝ` monotone nondecreasing equals `R_5 - H^5`.
   - At `k = 6` (even): no finite sum `∑ c_j [X, [X, f_j(H²)]] + ∑ W_qᴴ W_q` with `c_j ≥ 0` and
     `f_j : ℝ → ℝ` monotone nondecreasing on `[0, ∞)` (Zhang's exact even-`k` hypothesis) equals
     `R_6 - H^6`, and likewise no such sum with `F_j(H) = g_j(H)` (`g_j` monotone on `ℝ`) equals
     `R_6 - H^6`. -/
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
  intro A B H X E1
  have hAh : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.conjTranspose_apply]
  have hBh : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.conjTranspose_apply]
  have hXh : X.IsHermitian := hAh.sub hBh
  have hA_pd : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hAh, fun v hv => ?_⟩
    have hqf : (star v ⬝ᵥ (A *ᵥ v)).re =
        3 * ‖v 0 + v 1 / 3‖ ^ 2 + (8 / 3 : ℝ) * ‖v 1 + 3 * v 2 / 8‖ ^ 2 + (5 / 8 : ℝ) * ‖v 2‖ ^ 2 := by
      simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
        Complex.normSq_apply, Complex.sq_norm, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im]
      ring
    have him : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
      exact Complex.conj_eq_iff_im.mp (by
        have h1 : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
          calc star (star v ⬝ᵥ (A *ᵥ v)) = star (A *ᵥ v) ⬝ᵥ v := by
                simp [dotProduct, mul_comm]
            _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
            _ = star v ⬝ᵥ (A *ᵥ v) := by rw [hAh.eq, Matrix.dotProduct_mulVec]
        simpa [Complex.star_def] using h1)
    rw [Complex.lt_def]
    refine ⟨?_, by simp [him]⟩
    rw [Complex.zero_re, hqf]
    by_contra hle; push Not at hle
    have h0 : ‖v 0 + v 1 / 3‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 + v 1 / 3‖, sq_nonneg ‖v 1 + 3 * v 2 / 8‖, sq_nonneg ‖v 2‖]
    have h1 : ‖v 1 + 3 * v 2 / 8‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 + v 1 / 3‖, sq_nonneg ‖v 1 + 3 * v 2 / 8‖, sq_nonneg ‖v 2‖]
    have h2 : ‖v 2‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 + v 1 / 3‖, sq_nonneg ‖v 1 + 3 * v 2 / 8‖, sq_nonneg ‖v 2‖]
    have hv2 : v 2 = 0 := norm_eq_zero.mp h2
    have hv1 : v 1 = 0 := by
      have := norm_eq_zero.mp h1; rw [hv2] at this; simpa using this
    have hv0 : v 0 = 0 := by
      have := norm_eq_zero.mp h0; rw [hv1] at this; simpa using this
    apply hv; ext i; fin_cases i <;> [exact hv0; exact hv1; exact hv2]
  have hB_pd : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hBh, fun v hv => ?_⟩
    have hqf : (star v ⬝ᵥ (B *ᵥ v)).re =
        3 * ‖v 0 - v 1 / 3‖ ^ 2 + (397 / 150 : ℝ) * ‖v 1 - 150 * v 2 / 397‖ ^ 2 +
          (247 / 397 : ℝ) * ‖v 2‖ ^ 2 := by
      simp only [B, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
        Complex.normSq_apply, Complex.sq_norm, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
      ring
    have him : (star v ⬝ᵥ (B *ᵥ v)).im = 0 := by
      exact Complex.conj_eq_iff_im.mp (by
        have h1 : star (star v ⬝ᵥ (B *ᵥ v)) = star v ⬝ᵥ (B *ᵥ v) := by
          calc star (star v ⬝ᵥ (B *ᵥ v)) = star (B *ᵥ v) ⬝ᵥ v := by
                simp [dotProduct, mul_comm]
            _ = (star v ᵥ* Bᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
            _ = star v ⬝ᵥ (B *ᵥ v) := by rw [hBh.eq, Matrix.dotProduct_mulVec]
        simpa [Complex.star_def] using h1)
    rw [Complex.lt_def]
    refine ⟨?_, by simp [him]⟩
    rw [Complex.zero_re, hqf]
    by_contra hle; push Not at hle
    have h0 : ‖v 0 - v 1 / 3‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 - v 1 / 3‖, sq_nonneg ‖v 1 - 150 * v 2 / 397‖, sq_nonneg ‖v 2‖]
    have h1 : ‖v 1 - 150 * v 2 / 397‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 - v 1 / 3‖, sq_nonneg ‖v 1 - 150 * v 2 / 397‖, sq_nonneg ‖v 2‖]
    have h2 : ‖v 2‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 - v 1 / 3‖, sq_nonneg ‖v 1 - 150 * v 2 / 397‖, sq_nonneg ‖v 2‖]
    have hv2 : v 2 = 0 := norm_eq_zero.mp h2
    have hv1 : v 1 = 0 := by
      have := norm_eq_zero.mp h1; rw [hv2] at this; simpa using this
    have hv0 : v 0 = 0 := by
      have := norm_eq_zero.mp h0; rw [hv1] at this; simpa using this
    apply hv; ext i; fin_cases i <;> [exact hv0; exact hv1; exact hv2]
  have hH_diag : H = Matrix.diagonal ![(6 : ℂ), (299 / 50 : ℂ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, A, B, Matrix.diagonal] <;> norm_num
  have hE1_tr : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, (E1 * M).trace = M 0 0 := fun M => by
    simp [E1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have hH5 : (H ^ 5) 0 0 = (6 : ℂ) ^ 5 := by rw [hH_diag, Matrix.diagonal_pow]; simp
  have hH6 : (H ^ 6) 0 0 = (6 : ℂ) ^ 6 := by rw [hH_diag, Matrix.diagonal_pow]; simp
  have hd5 : ((E1 * (symmBinomialOpC A B 5 - H ^ 5)).trace).re = -145562 / 15625 := by
    rw [hE1_tr, Matrix.sub_apply, hH5, symmBinomialOpC_five]
    dsimp only [A, B]
    simp
    norm_num
  have hd6 : ((E1 * (symmBinomialOpC A B 6 - H ^ 6)).trace).re = -649928561 / 1250000 := by
    rw [hE1_tr, Matrix.sub_apply, hH6, symmBinomialOpC_six]
    dsimp only [A, B]
    simp
    norm_num
  refine ⟨hA_pd, hB_pd, hH_diag, hd5, hd6, ?_, ?_⟩
  · intro m l c hc f hf W decomp
    have hnn : 0 ≤ ((E1 * decomp).trace).re :=
      top_proj_decomp_nonneg hXh m l c hc
        (fun j => f j 6) (fun j => f j (299 / 50)) (fun j => f j 2)
        (fun j => hf j (by norm_num)) (fun j => hf j (by norm_num)) W
    constructor
    · intro heq; rw [heq] at hnn; linarith
    · intro heq; rw [heq] at hnn; linarith
  · intro m l c hc f hf W decompEven
    have hnn : 0 ≤ ((E1 * decompEven).trace).re :=
      top_proj_decomp_nonneg hXh m l c hc
        (fun j => f j (6 ^ 2)) (fun j => f j ((299 / 50) ^ 2)) (fun j => f j (2 ^ 2))
        (fun j => hf j (by norm_num) (by norm_num) (by norm_num))
        (fun j => hf j (by norm_num) (by norm_num) (by norm_num)) W
    intro heq; rw [heq] at hnn; linarith

end ZhangProp51AndThm53Obstruction

/-! ## Concrete Non-Vacuity Witness -/

example :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![3, 1, 0; 1, 3, 1; 0, 1, 1]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![3, -1, 0; -1, (149 / 50 : ℂ), -1; 0, -1, 1]
    let E1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    A.PosDef ∧ B.PosDef ∧
      ((E1 * (symmBinomialOpC A B 5 - (A + B) ^ 5)).trace).re < 0 ∧
      ((E1 * (symmBinomialOpC A B 6 - (A + B) ^ 6)).trace).re < 0 := by
  have h := zhang_thm53_commutator_sos_nonexistence_k5_k6
  dsimp only at h
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · linarith [h.2.2.2.1]
  · linarith [h.2.2.2.2.1]

end ZhangMajorization
