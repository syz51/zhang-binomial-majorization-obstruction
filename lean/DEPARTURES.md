# Paper-to-Lean Representation Notes (`DEPARTURES.md`)

**Zero mathematical gaps (Bucket B = 0).** Every numbered theorem, proposition, and lemma in [`paper/zhang-binomial-majorization-obstruction.pdf`](../paper/zhang-binomial-majorization-obstruction.pdf) — Theorem 1 (Parts (i), (ii), and (iii), including all-dimension commuting equality, nonneg-trace odd-degree sufficiency for every $`n \ge 0`$ covering $`\mathcal{H}_2^{+}`$ for every $`k \ge 0`$, strict trace failure for negative-trace noncommuting $`2 \times 2`$ pairs, and strict odd-degree failure for every $`n \ge 2`$ on the $`3 \times 3`$ positive-trace pair), Proposition 2 (including all four exact trace and top-eigenvalue equalities), Theorem 3 (including strict positive definiteness `Matrix.PosDef`, exact negative top-projection traces, and nonexistence of Zhang eq. (5.1) decompositions under both `Monotone` $`f_j(H)`$ at $`k = 5, 6`$ and `MonotoneOn ... (Set.Ici 0)` $`f_j(H^2)`$ at $`k = 6`$), Lemma 5, and Lemma 6 (directly over $`\mathbb{R}`$) — is formally verified in Lean 4 directly from standard Mathlib definitions across **9 comparator-checked theorems** and **five independent kernels in three languages**.

## Bucket A — Standard Mathlib Representational Conventions

1. **Zero-indexed `Fin d` vs. one-indexed $`1, \dots, d`$.**
   - *Manuscript:* Indexes sorted eigenvalues from $`1`$ to $`d`$ ($`\lambda_1 \ge \dots \ge \lambda_d`$) and writes the top coordinate projection as $`E_1 = E_{11}`$.
   - *Lean 4:* Indexes Mathlib `Matrix.IsHermitian.eigenvalues₀` and matrix coordinates from `0` to `d - 1` via `Fin d` (e.g., top eigenvalue is `hH.eigenvalues₀ 0`, top coordinate projection is `!![1, 0, 0; 0, 0, 0; 0, 0, 0]`, and `E1 * M` picks out entry `(0, 0)`).

2. **Real part `.re` on `ℂ`-valued `Matrix.trace` for Hermitian matrices.**
   - *Manuscript:* Writes real-valued inequalities directly on $`\mathrm{tr}(M)`$ for Hermitian $`M \in \mathcal{H}_n`$.
   - *Lean 4:* `Matrix.trace` has codomain `ℂ` on `Matrix n n ℂ`, so inequalities are stated on `(M.trace).re` (which equals `M.trace` for Hermitian `M`, whose trace has zero imaginary part).

3. **Diagonal functional calculus for diagonal $`H = \mathrm{diag}(6, 299/50, 2)`$ in Theorem 3.**
   - *Manuscript:* Writes $`f_j(H)`$ and $`f_j(H^2)`$ in Zhang's eq. (5.1).
   - *Lean 4:* Since $`H = \mathrm{diag}(6, 299/50, 2)`$ is already diagonal, functional calculus evaluates identically to `Matrix.diagonal ![(f j 6 : ℂ), (f j (299 / 50) : ℂ), (f j 2 : ℂ)]` (and `Matrix.diagonal ![(f j (6 ^ 2) : ℂ), (f j ((299 / 50) ^ 2) : ℂ), (f j (2 ^ 2) : ℂ)]` for $`f_j(H^2)`$).

4. **Contextual numerical evaluations and empirical benchmarks in prose and Table 1.**
   - All 9 comparator-checked theorems (Theorems 1 and 3, Proposition 2, Lemmas 5 and 6) and the 2 raw-Mathlib headline corollaries (`Headline.lean`) are 100% formally verified in Lean 4 with exact algebraic/rational statements.
   - Contextual decimal approximations and exploratory numerical extensions — namely the decimal eigenvalues `8.565281 < 11.353708` in Proposition 2, the Kumar–Meka Footnote 2 check (`tr(R_5) = -138 < -123 = tr(H^5)`), the $`20{,}000`$-sample $`3 \times 3`$ complex GUE empirical failure rates (`18.17%` at $`k = 5`$, `15.485%` at $`k = 7`$), and the Table 1 numerical rows for $`k = 3, 4, 7, 8, 9, 10`$ alongside the 60-digit FLINT/Arb confirmation that weak majorization $`\lambda(H^k) \prec_w \lambda(R_k)`$ remains strictly positive on the $`3 \times 3`$ SPD witness for $`k = 5, \dots, 10`$ — are independently cross-checked in [`scripts/verify_flint.py`](../scripts/verify_flint.py).

## Bucket B — Avoidable Statement Weakenings or Omitted Bounds

None (`Bucket B = 0`).
