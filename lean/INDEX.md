# 1-to-1 Manuscript-to-Lean Theorem Index (`lean/INDEX.md`)

Every numbered original theorem and lemma in [`../paper/zhang-binomial-majorization-obstruction.pdf`](../paper/zhang-binomial-majorization-obstruction.pdf) is formalized end-to-end in Lean 4 (`leanprover/lean4:v4.36.0`, pinned Mathlib `v4.36.0`, `autoImplicit = false`) directly from standard Mathlib definitions with **zero `sorry`** and **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only).

To separate genuine original results from known/classical prerequisites and supporting examples formalized for completeness, declarations are split strictly into **Table A** and **Table B**.

## Table A — Original Main Results & Substantive Technical Propositions

All **4** original declarations below are exported in [`Statement.lean`](Statement.lean) and verified against [`Solution.lean`](Solution.lean) by [`comparator.json`](comparator.json) across five independent Lean 4 kernels in three programming languages.

| Printed Number | Paper Statement | Lean 4 Declaration (`ZhangMajorization.*`) | Source File | Comparator Checked |
| :--- | :--- | :--- | :--- | :---: |
| **Theorem 1(i)** | Unconditional $`2 \times 2`$ even-degree weak majorization $`\lambda((A + B)^{2n}) \prec_w \lambda(R_{2n}(A, B))`$ for all $`A, B \in \mathcal{H}_2`$ and every $`n \ge 0`$ | `ZhangMajorization.zhang_conj55_d2_even_matrix` | [`ZhangConj55.lean`](ZhangMajorization/ZhangConj55.lean) | Yes |
| **Theorem 1(ii)** | Complete $`2 \times 2`$ odd-degree classification: for noncommuting $`A, B \in \mathcal{H}_2`$ ($`AB \neq BA`$) and every odd $`2n + 1 \ge 5`$, $`\lambda((A + B)^{2n+1}) \prec_w \lambda(R_{2n+1}(A, B)) \iff \mathrm{tr}(A + B) \ge 0`$, with strict trace failure when $`\mathrm{tr}(A + B) < 0`$ | `ZhangMajorization.zhang_conj55_d2_odd_iff_matrix` | [`ZhangConj55.lean`](ZhangMajorization/ZhangConj55.lean) | Yes |
| **Theorem 2** | Explicit $`3 \times 3`$ strictly SPD simple-spectrum obstruction to Zhang Proposition 5.1 and Theorem 5.3 eq. (5.1) at $`k = 5, 6`$ (covering both $`f_j(H)`$ and Zhang's even degree $`k`$ hypothesis $`f_j(H^2)`$) | `ZhangMajorization.zhang_thm53_commutator_sos_nonexistence_k5_k6` | [`ZhangProp51Obstruction.lean`](ZhangMajorization/ZhangProp51Obstruction.lean) | Yes |
| **Lemma 6** | Exact tridiagonal degenerate-top mechanism over $`\mathbb{R}`$: $`(D_5)_{11} = -6 a^2 b^2 (h_1 - h_3)`$ and $`(D_6)_{11} = -2 a^2 b^2 (h_1 - h_3)(13 h_1 + 5 h_3)`$ | `ZhangMajorization.tridiagonal_degenerate_top_d5_d6` | [`ZhangProp51Obstruction.lean`](ZhangMajorization/ZhangProp51Obstruction.lean) | Yes |

### Headline Five-Minute Referee Showcase (`Headline.lean`)

Two self-contained flagship corollaries stated **exclusively in raw Mathlib primitives** (zero custom definitions from `Defs.lean`) plus two concrete non-vacuity `example` witnesses are verified by `lake build --wfail`, `leanchecker`, `leanchecker-paranoid`, and `lean4lean --fresh`:

| Showcase Target | Description | Lean 4 Declaration (`ZhangMajorization.Headline.*`) | Source File |
| :--- | :--- | :--- | :--- |
| **Theorem 1** | Raw-Mathlib statement of complete $`2 \times 2`$ even-degree and noncommuting odd-degree classification (plus concrete Pauli $`k = 4`$ witness) | `elementary_zhang_conj55_d2` | [`Headline.lean`](Headline.lean) |
| **Theorem 2** | Raw-Mathlib statement of $`3 \times 3`$ SPD obstruction to Zhang Prop. 5.1 & Thm. 5.3 eq. (5.1) at $`k = 5, 6`$ (plus concrete negativity witness) | `elementary_zhang_3x3_spd_obstruction` | [`Headline.lean`](Headline.lean) |

## Table B — Known / Classical Prerequisites & Supporting Examples Formalized for Completeness

The following **5** known prerequisites, classical identities, and supporting remark/example checks are formally proved inside [`Solution.lean`](Solution.lean) and verified by `lake build --wfail`, `leanchecker`, `leanchecker-paranoid`, and `lean4lean --fresh`, but are **deliberately excluded** from [`Statement.lean`](Statement.lean) and [`comparator.json`](comparator.json) so headline comparator counts reflect only genuine original results (never counted as novel math):

| Printed Number / Location | Description | Lean 4 Declaration (`ZhangMajorization.*`) | Source File | Verification |
| :--- | :--- | :--- | :--- | :--- |
| **Proposition 5** `(Known; Zhang 2027, Lemma 2.3)` | Basis-free top-eigenspace double-commutator positivity $`\mathrm{Re}\,\mathrm{tr}(E [X, [X, F]]) \ge 0`$ | `ZhangMajorization.zhang_lemma23_top_proj_nonneg` | [`ZhangProp51Obstruction.lean`](ZhangMajorization/ZhangProp51Obstruction.lean) | `--wfail` + `leanchecker` + `lean4lean` |
| **Remark 3** *(supporting observation)* | Direct-sum $`3 \times 3`$ indefinite Hermitian pair with $`\mathrm{tr}(A + B) = 2 > 0`$ failing in trace for all odd $`2n + 1 \ge 5`$ (exact gap $`-40`$ at $`k = 5`$) | `ZhangMajorization.zhang_conj55_d3_pos_trace_odd_counterexample` | [`ZhangConj55.lean`](ZhangMajorization/ZhangConj55.lean) | `--wfail` + `leanchecker` + `lean4lean` |
| **Example 4** *(supporting example)* | Pauli $`f^{(4)} > 0`$ separation of Kumar–Meka trace dominance from weak majorization at $`d = 2`$ | `ZhangMajorization.f_fourth_pos_separates_km9_from_weak_maj_matrix` | [`ZhangConj55.lean`](ZhangMajorization/ZhangConj55.lean) | `--wfail` + `leanchecker` + `lean4lean` |
| **Section 1** *(classical binomial theorem)* | All-dimension commuting equality $`AB = BA \implies R_k(A, B) = (A + B)^k`$ for every $`k \ge 0`$ | `ZhangMajorization.zhang_commuting_eq` | [`ZhangConj55.lean`](ZhangMajorization/ZhangConj55.lean) | `--wfail` + `leanchecker` + `lean4lean` |
| **Section 2 proof** *(sufficiency helper)* | All $`n`$ ($`n \ge 0`$, including $`k = 1, 3`$) nonnegative-trace odd-degree sufficiency on $`\mathcal{H}_2`$ | `ZhangMajorization.zhang_conj55_d2_odd_nonneg_trace_matrix` | [`ZhangConj55.lean`](ZhangMajorization/ZhangConj55.lean) | `--wfail` + `leanchecker` + `lean4lean` |
