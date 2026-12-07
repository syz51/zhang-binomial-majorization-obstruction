import ZhangMajorization.Defs

/-!
# Qubit Bloch-Plane Operator Lift & Scalar Convexity Lemmas (`ZhangMajorization.QubitSpectrum`)

Provides:
1. Basic PSD trace nonnegativity helpers (`frobSq_nonneg`,
   `re_trace_conjTranspose_mul_posSemidef_mul_nonneg`).
2. Exact trace and squared Bloch radius of the symmetric operator lift `R_f(A, B)` on the
   real Bloch plane (`qubit_operator_lift_trace_and_bloch_norm`).
3. Scalar convexity and strict concavity lemmas for the even/odd binomial power components
   `fEven`, `fOdd`, yielding the `2 × 2` scalar inequalities for Zhang's Conjecture 5.5.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace ZhangMajorization

section TraceHelpers

variable {n : Type*} [Fintype n]

lemma frobSq_nonneg (M : Matrix n n ℂ) : 0 ≤ frobSq M := by
  have hpsd : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  exact (Complex.le_def.mp hpsd.trace_nonneg).1

lemma re_trace_conjTranspose_mul_posSemidef_mul_nonneg {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (X : Matrix n n ℂ) :
    0 ≤ ((Xᴴ * M * X).trace).re := by
  have hpsd : (Xᴴ * M * X).PosSemidef := hM.conjTranspose_mul_mul_same X
  exact (Complex.le_def.mp hpsd.trace_nonneg).1

end TraceHelpers

section QubitOperatorLift

/-- Even and odd parts of `t ↦ f(c + t)` around the mean trace center `c`. -/
noncomputable def fEven (f : ℝ → ℝ) (c t : ℝ) : ℝ := (f (c + t) + f (c - t)) / 2
noncomputable def fOdd (f : ℝ → ℝ) (c t : ℝ) : ℝ := (f (c + t) - f (c - t)) / 2

/-- Exact `2 × 2` operator-lift trace and squared Bloch radius on the real Bloch plane. -/
theorem qubit_operator_lift_trace_and_bloch_norm (f : ℝ → ℝ)
    (cA cB α β cosθ sinθ : ℝ) (hcs : cosθ ^ 2 + sinθ ^ 2 = 1) :
    let P_p : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let P_m : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let Q_p : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 2 : ℝ) • !![1 + cosθ, sinθ; sinθ, 1 - cosθ]
    let Q_m : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 2 : ℝ) • !![1 - cosθ, -sinθ; -sinθ, 1 + cosθ]
    let R_f :=
      (f ((cA + α) + (cB + β)) / 2) • (P_p * Q_p + Q_p * P_p)
      + (f ((cA + α) + (cB - β)) / 2) • (P_p * Q_m + Q_m * P_p)
      + (f ((cA - α) + (cB + β)) / 2) • (P_m * Q_p + Q_p * P_m)
      + (f ((cA - α) + (cB - β)) / 2) • (P_m * Q_m + Q_m * P_m)
    let c := cA + cB
    let p := (1 + cosθ) / 2
    let q := (1 - cosθ) / 2
    let center := p * fEven f c (α + β) + q * fEven f c (α - β)
    let radSq := p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2
    R_f.trace = 2 * center ∧
      (R_f - center • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (R_f - center • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = radSq • 1 := by
  intro P_p P_m Q_p Q_m R_f c p q center radSq
  have heq1 : (cA + α) + (cB + β) = c + (α + β) := by ring
  have heq2 : (cA + α) + (cB - β) = c + (α - β) := by ring
  have heq3 : (cA - α) + (cB + β) = c - (α - β) := by ring
  have heq4 : (cA - α) + (cB - β) = c - (α + β) := by ring
  set v1 := f (c + (α + β))
  set v2 := f (c + (α - β))
  set v3 := f (c - (α - β))
  set v4 := f (c - (α + β))
  have hRf_eq : R_f = !![(1 + cosθ) / 2 * v1 + (1 - cosθ) / 2 * v2,
        sinθ / 4 * (v1 - v2 + v3 - v4);
      sinθ / 4 * (v1 - v2 + v3 - v4),
        (1 - cosθ) / 2 * v3 + (1 + cosθ) / 2 * v4] := by
    dsimp only [R_f, P_p, P_m, Q_p, Q_m]
    rw [heq1, heq2, heq3, heq4]
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp; ring
  have hcenter : center = ((1 + cosθ) * (v1 + v4) + (1 - cosθ) * (v2 + v3)) / 4 := by
    dsimp only [center, p, q, fEven]; ring
  have hradSq : radSq = ((1 + cosθ) * (v1 - v4) ^ 2 + (1 - cosθ) * (v2 - v3) ^ 2) / 8 := by
    dsimp only [radSq, p, q, fOdd]; ring
  refine ⟨?_, ?_⟩
  · rw [hRf_eq, hcenter]
    simp [Matrix.trace, Matrix.diag]; ring
  · rw [hRf_eq, hcenter, hradSq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination ((v1 - v2 + v3 - v4) ^ 2 / 16) * hcs | ring

/-- Elementary convexity of `u ↦ u^m` on `[0, ∞)` for every `m : ℕ`. -/
lemma pow_convex_combo_le (m : ℕ) {p q x y : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p * x + q * y) ^ m ≤ p * x ^ m + q * y ^ m := by
  induction m with
  | zero => simp [hpq]
  | succ k ih =>
    have hnonneg : 0 ≤ p * x + q * y := by positivity
    have hmul : (p * x + q * y) ^ (k + 1) ≤ (p * x + q * y) * (p * x ^ k + q * y ^ k) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih hnonneg
    have hcheb : (p * x + q * y) * (p * x ^ k + q * y ^ k) ≤ p * x ^ (k + 1) + q * y ^ (k + 1) := by
      have hdiff :
          p * x ^ (k + 1) + q * y ^ (k + 1) - (p * x + q * y) * (p * x ^ k + q * y ^ k) =
            p * q * (x - y) * (x ^ k - y ^ k) := by
        have hp1 : p * (1 - p) = p * q := by nlinarith
        have hq1 : q * (1 - q) = p * q := by nlinarith
        calc
          p * x ^ (k + 1) + q * y ^ (k + 1) - (p * x + q * y) * (p * x ^ k + q * y ^ k)
              = p * (1 - p) * x ^ (k + 1) + q * (1 - q) * y ^ (k + 1)
                - p * q * (x * y ^ k + y * x ^ k) := by ring
          _ = p * q * x ^ (k + 1) + p * q * y ^ (k + 1) - p * q * (x * y ^ k + y * x ^ k) := by
              rw [hp1, hq1]
          _ = p * q * (x - y) * (x ^ k - y ^ k) := by ring
      have hmono : 0 ≤ (x - y) * (x ^ k - y ^ k) := by
        rcases le_total x y with hxy | hyx
        · have hpk : x ^ k ≤ y ^ k := pow_le_pow_left₀ hx hxy k
          nlinarith
        · have hpk : y ^ k ≤ x ^ k := pow_le_pow_left₀ hy hyx k
          nlinarith
      nlinarith [mul_nonneg (mul_nonneg hp hq) hmono]
    linarith

lemma pow_convex_combo_lt {m : ℕ} (hm : 2 ≤ m) {p q x y : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    (p * x + q * y) ^ m < p * x ^ m + q * y ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1 : (p * x + q * y) ^ (k + 1) ≤ p * x ^ (k + 1) + q * y ^ (k + 1) :=
    pow_convex_combo_le (k + 1) (le_of_lt hp) (le_of_lt hq) hpq hx hy
  have hnonneg : 0 ≤ p * x + q * y := by positivity
  have hmul : (p * x + q * y) ^ (k + 2) ≤ (p * x + q * y) * (p * x ^ (k + 1) + q * y ^ (k + 1)) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h1 hnonneg
  have hdiff :
      p * x ^ (k + 2) + q * y ^ (k + 2) - (p * x + q * y) * (p * x ^ (k + 1) + q * y ^ (k + 1)) =
        p * q * (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by
    have hp1 : p * (1 - p) = p * q := by nlinarith
    have hq1 : q * (1 - q) = p * q := by nlinarith
    calc
      p * x ^ (k + 2) + q * y ^ (k + 2) - (p * x + q * y) * (p * x ^ (k + 1) + q * y ^ (k + 1))
          = p * (1 - p) * x ^ (k + 2) + q * (1 - q) * y ^ (k + 2)
            - p * q * (x * y ^ (k + 1) + y * x ^ (k + 1)) := by ring
      _ = p * q * x ^ (k + 2) + p * q * y ^ (k + 2)
          - p * q * (x * y ^ (k + 1) + y * x ^ (k + 1)) := by rw [hp1, hq1]
      _ = p * q * (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by ring
  have hpos : 0 < (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · have hlt : x ^ (k + 1) < y ^ (k + 1) := pow_lt_pow_left₀ hxy hx (Nat.succ_ne_zero k)
      nlinarith
    · have hlt : y ^ (k + 1) < x ^ (k + 1) := pow_lt_pow_left₀ hyx hy (Nat.succ_ne_zero k)
      nlinarith
  have hstrict : 0 < p * q * (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by
    have hpq_pos : 0 < p * q := mul_pos hp hq
    nlinarith
  linarith

/-- Even/odd binomial expansions of `(c + t)^k ± (c - t)^k`. -/
lemma fEven_pow_eq (k : ℕ) (c t : ℝ) :
    fEven (fun x => x ^ k) c t =
      ∑ j ∈ Finset.range (k + 1),
        if Even j then (Nat.choose k j : ℝ) * c ^ (k - j) * (t ^ 2) ^ (j / 2) else 0 := by
  unfold fEven
  dsimp only
  rw [add_comm c t, add_pow, sub_eq_add_neg, add_comm c (-t), add_pow]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have hneg : (-t) ^ (m + m) = t ^ (m + m) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    have hdiv : (m + m) / 2 = m := by omega
    rw [ite_eq_left hev, hneg, hdiv]
    have ht2 : t ^ (m + m) = (t ^ 2) ^ m := by rw [← two_mul, pow_mul]
    rw [ht2]
    ring
  · have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    have hneg : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    rw [ite_eq_right hodd, hneg]
    ring

lemma fOdd_pow_eq (k : ℕ) (c t : ℝ) :
    fOdd (fun x => x ^ k) c t =
      t * ∑ j ∈ Finset.range (k + 1),
        if Odd j then (Nat.choose k j : ℝ) * c ^ (k - j) * (t ^ 2) ^ (j / 2) else 0 := by
  unfold fOdd
  dsimp only
  rw [add_comm c t, add_pow, sub_eq_add_neg c t, add_comm c (-t), add_pow,
    ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hnot : ¬ Odd (m + m) := by
      rw [Nat.not_odd_iff_even]; exact ⟨m, rfl⟩
    have hneg : (-t) ^ (m + m) = t ^ (m + m) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    rw [ite_eq_right hnot, hneg]
    ring
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hneg : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [ite_eq_left hodd, hneg, hdiv]
    have ht2 : t ^ (2 * m + 1) = (t ^ 2) ^ m * t := by rw [pow_succ, pow_mul]
    rw [ht2]
    ring

private lemma sq_sum_nonneg_poly_convex {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (e : ι → ℕ) (ha : ∀ j ∈ s, 0 ≤ a j)
    {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p * x + q * y) * (∑ j ∈ s, a j * (p * x + q * y) ^ (e j)) ^ 2 ≤
      p * (x * (∑ j ∈ s, a j * x ^ (e j)) ^ 2) +
        q * (y * (∑ j ∈ s, a j * y ^ (e j)) ^ 2) := by
  set u := p * x + q * y
  have expand : ∀ z : ℝ,
      z * (∑ j ∈ s, a j * z ^ (e j)) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, (a i * a j) * z ^ (e i + e j + 1) := by
    intro z
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, pow_add]
    ring
  rw [expand u, expand x, expand y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hcoef : 0 ≤ a i * a j := mul_nonneg (ha i hi) (ha j hj)
  have hpow := pow_convex_combo_le (e i + e j + 1) hp hq hpq hx hy
  nlinarith

/-- Scalar Bloch-plane weak majorization for all even `k = 2n ≥ 0` and all `c ∈ ℝ`. -/
theorem zhang_conj55_d2_even_all_k (n : ℕ) (c α β p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    let f := fun x : ℝ => x ^ (2 * n)
    let r := Real.sqrt (p * (α + β) ^ 2 + q * (α - β) ^ 2)
    fEven f c r ≤ p * fEven f c (α + β) + q * fEven f c (α - β) ∧
      fEven f c r + |fOdd f c r| ≤
        p * fEven f c (α + β) + q * fEven f c (α - β) +
          Real.sqrt (p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2) := by
  intro f r
  set x := (α + β) ^ 2
  set y := (α - β) ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hr2 : r ^ 2 = p * x + q * y := Real.sq_sqrt (by positivity)
  have htrace : fEven f c r ≤ p * fEven f c (α + β) + q * fEven f c (α - β) := by
    simp only [f, fEven_pow_eq, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hev : Even j
    · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev]
      have hsub_ev : Even (2 * n - j) := by
        rcases hev with ⟨m, rfl⟩
        have hle : m + m ≤ 2 * n := by
          have := Finset.mem_range.mp hj; omega
        exact ⟨n - m, by omega⟩
      have hc_nn : 0 ≤ c ^ (2 * n - j) := hsub_ev.pow_nonneg c
      have hcoef : 0 ≤ (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j) :=
        mul_nonneg (Nat.cast_nonneg _) hc_nn
      have hpow := pow_convex_combo_le (j / 2) hp hq hpq hx hy
      nlinarith
    · simp [hev]
  have hodd_sq : (fOdd f c r) ^ 2 ≤ p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2 := by
    have hfactor : ∀ t : ℝ,
        (fOdd f c t) ^ 2 =
          c ^ 2 * (t ^ 2 * (∑ j ∈ Finset.range (2 * n + 1),
            (if Odd j then (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j - 1) else 0) *
              (t ^ 2) ^ (j / 2)) ^ 2) := by
      intro t
      rw [fOdd_pow_eq]
      have hsum :
          (∑ j ∈ Finset.range (2 * n + 1),
            if Odd j then (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j) * (t ^ 2) ^ (j / 2) else 0) =
          c * ∑ j ∈ Finset.range (2 * n + 1),
            (if Odd j then (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j - 1) else 0) *
              (t ^ 2) ^ (j / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases hodd : Odd j
        · rw [ite_eq_left hodd, ite_eq_left hodd]
          have hj_lt : j < 2 * n := by
            have hle : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rcases hodd with ⟨m, rfl⟩; omega
          have hexp : 2 * n - j = (2 * n - j - 1) + 1 := by omega
          conv_lhs => rw [hexp, pow_succ]
          ring
        · simp [hodd]
      rw [hsum]
      ring
    rw [hfactor r, hfactor (α + β), hfactor (α - β), hr2]
    have ha : ∀ j ∈ Finset.range (2 * n + 1),
        0 ≤ (if Odd j then (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j - 1) else 0) := by
      intro j hj
      by_cases hodd : Odd j
      · rw [ite_eq_left hodd]
        have hev : Even (2 * n - j - 1) := by
          have hle : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rcases hodd with ⟨m, rfl⟩
          exact ⟨n - m - 1, by omega⟩
        exact mul_nonneg (Nat.cast_nonneg _) (hev.pow_nonneg c)
      · simp [hodd]
    have hconv := sq_sum_nonneg_poly_convex (Finset.range (2 * n + 1))
      (fun j => if Odd j then (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j - 1) else 0)
      (fun j => j / 2) ha hp hq hpq hx hy
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    nlinarith
  have hrad : |fOdd f c r| ≤ Real.sqrt (p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hodd_sq
  exact ⟨htrace, by linarith⟩

/-- Scalar Bloch-plane weak majorization for odd `k = 2n + 1` and nonnegative trace `c ≥ 0`. -/
theorem zhang_conj55_d2_odd_nonneg_trace (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (α β p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    let f := fun x : ℝ => x ^ (2 * n + 1)
    let r := Real.sqrt (p * (α + β) ^ 2 + q * (α - β) ^ 2)
    fEven f c r ≤ p * fEven f c (α + β) + q * fEven f c (α - β) ∧
      fEven f c r + |fOdd f c r| ≤
        p * fEven f c (α + β) + q * fEven f c (α - β) +
          Real.sqrt (p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2) := by
  intro f r
  set x := (α + β) ^ 2
  set y := (α - β) ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hr2 : r ^ 2 = p * x + q * y := Real.sq_sqrt (by positivity)
  have htrace : fEven f c r ≤ p * fEven f c (α + β) + q * fEven f c (α - β) := by
    simp only [f, fEven_pow_eq, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hev : Even j
    · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev]
      have hcoef : 0 ≤ (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc _)
      have hpow := pow_convex_combo_le (j / 2) hp hq hpq hx hy
      nlinarith
    · simp [hev]
  have hodd_sq : (fOdd f c r) ^ 2 ≤ p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2 := by
    have hfactor : ∀ t : ℝ,
        (fOdd f c t) ^ 2 =
          t ^ 2 * (∑ j ∈ Finset.range (2 * n + 2),
            (if Odd j then (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) else 0) *
              (t ^ 2) ^ (j / 2)) ^ 2 := by
      intro t
      rw [fOdd_pow_eq]
      have hsum :
          (∑ j ∈ Finset.range (2 * n + 2),
            if Odd j then (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) * (t ^ 2) ^ (j / 2) else 0) =
          ∑ j ∈ Finset.range (2 * n + 2),
            (if Odd j then (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) else 0) *
              (t ^ 2) ^ (j / 2) := by
        refine Finset.sum_congr rfl fun j _ => by by_cases hodd : Odd j <;> simp [hodd]
      rw [hsum]; ring
    rw [hfactor r, hfactor (α + β), hfactor (α - β), hr2]
    have ha : ∀ j ∈ Finset.range (2 * n + 2),
        0 ≤ (if Odd j then (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) else 0) := by
      intro j _
      by_cases hodd : Odd j
      · rw [ite_eq_left hodd]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc _)
      · simp [hodd]
    exact sq_sum_nonneg_poly_convex (Finset.range (2 * n + 2))
      (fun j => if Odd j then (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) else 0)
      (fun j => j / 2) ha hp hq hpq hx hy
  have hrad : |fOdd f c r| ≤ Real.sqrt (p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hodd_sq
  exact ⟨htrace, by linarith⟩

/-- Strict scalar trace failure for every odd `k = 2n + 1 ≥ 5`, `c < 0`, and noncommuting pair. -/
theorem zhang_conj55_d2_odd_neg_trace_strict_fail {n : ℕ} (hn : 2 ≤ n)
    {c α β p q : ℝ} (hc : c < 0) (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    let f := fun x : ℝ => x ^ (2 * n + 1)
    let r := Real.sqrt (p * (α + β) ^ 2 + q * (α - β) ^ 2)
    p * fEven f c (α + β) + q * fEven f c (α - β) < fEven f c r := by
  intro f r
  set x := (α + β) ^ 2
  set y := (α - β) ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hne : x ≠ y := by
    have hdiff : x - y = 4 * α * β := by ring
    nlinarith
  have hr2 : r ^ 2 = p * x + q * y := Real.sq_sqrt (by positivity)
  simp only [f, fEven_pow_eq, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum ?_ ?_
  · intro j hj
    by_cases hev : Even j
    · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev]
      have hsub_odd : Odd (2 * n + 1 - j) := by
        have hle : j ≤ 2 * n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases hev with ⟨m, rfl⟩
        exact ⟨n - m, by omega⟩
      have hc_neg : c ^ (2 * n + 1 - j) < 0 := hsub_odd.pow_neg hc
      have hcoef : (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_lt hc_neg)
      have hpow := pow_convex_combo_le (j / 2) (le_of_lt hp) (le_of_lt hq) hpq hx hy
      nlinarith
    · simp [hev]
  · refine ⟨4, Finset.mem_range.mpr (by omega), ?_⟩
    have hev4 : Even 4 := ⟨2, rfl⟩
    rw [ite_eq_left hev4, ite_eq_left hev4, ite_eq_left hev4]
    have hsub_odd : Odd (2 * n + 1 - 4) := ⟨n - 2, by omega⟩
    have hc_neg : c ^ (2 * n + 1 - 4) < 0 := hsub_odd.pow_neg hc
    have hch_pos : (0 : ℝ) < (Nat.choose (2 * n + 1) 4 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 4 ≤ 2 * n + 1)
    have hcoef_neg : (Nat.choose (2 * n + 1) 4 : ℝ) * c ^ (2 * n + 1 - 4) < 0 :=
      mul_neg_of_pos_of_neg hch_pos hc_neg
    have hpow_lt : (p * x + q * y) ^ 2 < p * x ^ 2 + q * y ^ 2 :=
      pow_convex_combo_lt (le_refl 2) hp hq hpq hx hy hne
    nlinarith

end QubitOperatorLift

end ZhangMajorization
