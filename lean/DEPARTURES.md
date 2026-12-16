# Paper-to-Lean Representation Notes (`DEPARTURES.md`)

**Zero mathematical gaps (Bucket B = 0).** Every original numbered theorem and technical lemma in [`paper/zhang-binomial-majorization-obstruction.pdf`](../paper/zhang-binomial-majorization-obstruction.pdf) — **Theorem 1** (Parts (i) and (ii): unconditional $`2 \times 2`$ even-degree weak majorization for every $`n \ge 0`$ and complete noncommuting odd-degree classification for every $`2n + 1 \ge 5`$ with strict trace failure when $`\mathrm{tr}(A + B) < 0`$), **Theorem 2** (strict positive definiteness `Matrix.PosDef`, exact negative top-projection traces, and nonexistence of Zhang eq. (5.1) decompositions under both `Monotone` $`f_j(H)`$ at $`k = 5, 6`$ and `MonotoneOn ... (Set.Ici 0)` $`f_j(H^2)`$ at $`k = 6`$), and **Lemma 6** (tridiagonal degenerate-top mechanism directly over $`\mathbb{R}`$) — is formally verified in Lean 4 directly from standard Mathlib definitions across **4 original Table-A comparator-checked theorems** and **five independent kernels in three languages** (plus **2** raw-Mathlib showcase theorems in [`Headline.lean`](Headline.lean)). In addition, all **5** Table-B completeness declarations (**Proposition 5** `(Known; Zhang 2027, Lemma 2.3)`, **Remark 3**, **Example 4**, classical commuting equality, and all $`n`$ nonnegative-trace odd-degree sufficiency) are formally proved in [`Solution.lean`](Solution.lean) and verified by `lake build --wfail`, `leanchecker`, `leanchecker-paranoid`, and `lean4lean --fresh`.

## Bucket A — Standard Mathlib Representational Conventions

1. **Zero-indexed `Fin d` vs. one-indexed $`1, \dots, d`$.**
   - *Manuscript:* Indexes sorted eigenvalues from $`1`$ to $`d`$ ($`\lambda_1 \ge \dots \ge \lambda_d`$) and writes the top coordinate projection as $`E_1 = E_{11}`$.
   - *Lean 4:* Indexes Mathlib `Matrix.IsHermitian.eigenvalues₀` and matrix coordinates from `0` to `d - 1` via `Fin d` (e.g., top eigenvalue is `hH.eigenvalues₀ 0`, top coordinate projection is `!![1, 0, 0; 0, 0, 0; 0, 0, 0]`, and `E1 * M` picks out entry `(0, 0)`).

2. **Real part `.re` on `ℂ`-valued `Matrix.trace` for Hermitian matrices.**
   - *Manuscript:* Writes real-valued inequalities directly on $`\mathrm{tr}(M)`$ for Hermitian $`M \in \mathcal{H}_n`$.
   - *Lean 4:* `Matrix.trace` has codomain `ℂ` on `Matrix n n ℂ`, so inequalities are stated on `(M.trace).re` (which equals `M.trace` for Hermitian `M`, whose trace has zero imaginary part).

3. **Diagonal functional calculus for diagonal $`H = \mathrm{diag}(6, 299/50, 2)`$ in Theorem 2.**
   - *Manuscript:* Writes $`f_j(H)`$ and $`f_j(H^2)`$ in Zhang's eq. (5.1).
   - *Lean 4:* Since $`H = \mathrm{diag}(6, 299/50, 2)`$ is already diagonal, functional calculus evaluates identically to `Matrix.diagonal ![(f j 6 : ℂ), (f j (299 / 50) : ℂ), (f j 2 : ℂ)]` (and `Matrix.diagonal ![(f j (6 ^ 2) : ℂ), (f j ((299 / 50) ^ 2) : ℂ), (f j (2 ^ 2) : ℂ)]` for $`f_j(H^2)`$).

4. **Contextual numerical evaluations and empirical benchmarks in prose and Table 1.**
   - All 4 original Table-A comparator-checked theorems (Theorems 1 and 2, Lemma 6), the 2 raw-Mathlib headline corollaries (`Headline.lean`), and all 5 Table-B completeness declarations (Proposition 5, Remark 3, Example 4, commuting equality, and all $`n`$ nonnegative-trace odd-degree sufficiency) are 100% formally verified in Lean 4 with exact algebraic/rational statements.
   - Contextual decimal approximations and exploratory numerical extensions — namely the decimal eigenvalues `8.565281 < 11.353708` and the shifted $`\mathcal{H}_2^{++}`$ specialization ($`A' = 2I_2 + \sigma_z, B' = 2I_2 + \sigma_x, g(x) = f(x - 4)`$) in Example 4, the Kumar–Meka Footnote 2 check (`tr(R_5) = -138 < -123 = tr(H^5)`), the $`20{,}000`$-sample $`3 \times 3`$ complex GUE empirical failure rates (`18.17%` at $`k = 5`$, `15.485%` at $`k = 7`$), and the Table 1 numerical rows for $`k = 3, 4, 7, 8, 9, 10`$ alongside the 60-digit FLINT/Arb confirmation that weak majorization $`\lambda(H^k) \prec_w \lambda(R_k)`$ remains strictly positive on the $`3 \times 3`$ SPD witness for $`k = 5, \dots, 10`$ — are independently cross-checked in [`scripts/verify_flint.py`](../scripts/verify_flint.py).

## Bucket B — Avoidable Statement Weakenings or Omitted Bounds

None (`Bucket B = 0`).
