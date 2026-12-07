# Theorem-to-Lean Declaration Map (`INDEX.md`)

Complete 1-to-1 correspondence between the numbered results in [`paper/zhang-binomial-majorization-obstruction.pdf`](../paper/zhang-binomial-majorization-obstruction.pdf) and the **9 theorems** checked by [`comparator.json`](comparator.json) (`Statement.lean` vs. `Solution.lean`) across five independent Lean 4 kernels in three languages.

| Printed Number | Paper Statement | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| **Theorem 1(i)** | Complete $`2 \times 2`$ even-degree weak majorization ($`\lambda((A+B)^{2n}) \prec_w \lambda(R_{2n}(A,B))`$) and all-dimension commuting equality ($`R_k(A,B) = (A+B)^k`$) | `ZhangMajorization.zhang_commuting_eq`, `ZhangMajorization.zhang_conj55_d2_even_matrix` | [`ZhangConj55.lean`](ZhangMajorization/ZhangConj55.lean) |
| **Theorem 1(ii)** | Complete $`2 \times 2`$ odd-degree classification: sufficiency for all $`n \ge 0`$ when $`\mathrm{tr}(A + B) \ge 0`$ (covering $`\mathcal{H}_2^{+}`$ for every $`k \ge 0`$), and for noncommuting pairs at odd $`2n + 1 \ge 5`$, weak majorization iff $`\mathrm{tr}(A + B) \ge 0`$ with strict trace failure when $`\mathrm{tr}(A + B) < 0`$ | `ZhangMajorization.zhang_conj55_d2_odd_nonneg_trace_matrix`, `ZhangMajorization.zhang_conj55_d2_odd_iff_matrix` | [`ZhangConj55.lean`](ZhangMajorization/ZhangConj55.lean) |
| **Theorem 1(iii)** | Explicit $`3 \times 3`$ indefinite Hermitian pair with $`\mathrm{tr}(A + B) = 2 > 0`$ failing $`\mathrm{tr}(R_{2n+1}) < \mathrm{tr}((A+B)^{2n+1})`$ for every $`n \ge 2`$ (exact gap $`-40`$ at $`k = 5`$) | `ZhangMajorization.zhang_conj55_d3_pos_trace_odd_counterexample` | [`ZhangConj55.lean`](ZhangMajorization/ZhangConj55.lean) |
| **Proposition 2** | Pauli $`f^{(4)} > 0`$ separation of Kumar–Meka trace dominance from weak majorization at $`d = 2`$ (exact traces $`2/25 < 4/25`$ and top eigenvalues $`2/25 + 6\sqrt{2} < 1/25 + 8\sqrt{2}`$) | `ZhangMajorization.f_fourth_pos_separates_km9_from_weak_maj_matrix` | [`ZhangConj55.lean`](ZhangMajorization/ZhangConj55.lean) |
| **Theorem 3** | Explicit $`3 \times 3`$ strictly SPD simple-spectrum obstruction to Zhang Proposition 5.1 and Theorem 5.3 eq. (5.1) at $`k = 5, 6`$ (covering both $`f_j(H)`$ and Zhang's even $`k`$ hypothesis $`f_j(H^2)`$) | `ZhangMajorization.zhang_thm53_commutator_sos_nonexistence_k5_k6` | [`ZhangProp51Obstruction.lean`](ZhangMajorization/ZhangProp51Obstruction.lean) |
| **Lemma 5** | Basis-free top-eigenspace double-commutator positivity $`\mathrm{Re}\,\mathrm{tr}(E [X, [X, F]]) \ge 0`$ (Zhang 2027, Lemma 2.3) | `ZhangMajorization.zhang_lemma23_top_proj_nonneg` | [`ZhangProp51Obstruction.lean`](ZhangMajorization/ZhangProp51Obstruction.lean) |
| **Lemma 6** | Exact tridiagonal degenerate-top mechanism over $`\mathbb{R}`$: $`(D_5)_{11} = -6 a^2 b^2 (h_1 - h_3)`$ and $`(D_6)_{11} = -2 a^2 b^2 (h_1 - h_3)(13 h_1 + 5 h_3)`$ | `ZhangMajorization.tridiagonal_degenerate_top_d5_d6` | [`ZhangProp51Obstruction.lean`](ZhangMajorization/ZhangProp51Obstruction.lean) |

## Elementary Wrapper-Free Showcase (`Headline.lean`)

In addition to the 9 comparator-checked theorems above, [`Headline.lean`](Headline.lean) proves two self-contained flagship corollaries (`elementary_zhang_conj55_d2_and_d3` and `elementary_zhang_3x3_spd_obstruction`) written exclusively in raw Mathlib expressions with zero custom definitions from `Defs.lean`.
