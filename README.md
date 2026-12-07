# Higher-Order Binomial Majorization: Complete 2×2 Classification and a 3×3 Positive Definite Obstruction to Zhang's Decomposition Template

[![Verification](https://github.com/syz51/zhang-binomial-majorization-obstruction/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/zhang-binomial-majorization-obstruction/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24947323.svg)](https://doi.org/10.5281/zenodo.24947323) [![License: MIT / CC BY 4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/zhang-binomial-majorization-obstruction.pdf)** · [Zenodo Preprint (`v1.0.0`)](https://doi.org/10.5281/zenodo.24947324) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/Statement.lean`](lean/Statement.lean)), and 60-digit FLINT/Arb + exact SymPy verification suite directly answering questions from Teng Zhang (*Linear Algebra Appl.* **755**, 2027, 42–57, `arXiv:2601.07286`) and Ravi Kumar & Raghu Meka (`arXiv:2611.33774`).

> **Companion-split provenance:** This focused short note is Paper 2 of 3 journal-ready papers separated from the earlier multi-part archival compendium [`syz51/matrix-multinomial-majorization-ncsos`](https://github.com/syz51/matrix-multinomial-majorization-ncsos) (`v1.1.0`, Zenodo Concept DOI [`10.5281/zenodo.24864983`](https://doi.org/10.5281/zenodo.24864983), Palomar [`PALOMAR-2026-12-06-000007`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000007&version=1)), alongside companion papers [`syz51/matrix-multinomial-schatten-majorization`](https://github.com/syz51/matrix-multinomial-schatten-majorization) and [`syz51/accretive-matrix-powers-jordan-ncsos`](https://github.com/syz51/accretive-matrix-powers-jordan-ncsos).

## Main Results

Let $`A, B \in \mathcal{H}_n`$ be Hermitian matrices, $`H := A + B`$, $`X := A - B`$, and let

$$
R_k(A, B) := \frac{1}{2}\sum_{p=0}^k \binom{k}{p}\bigl(A^p B^{k-p} + B^{k-p} A^p\bigr), \qquad D_k := R_k(A, B) - H^k.
$$

1. **Complete $`2 \times 2`$ classification for Zhang's Conjecture 5.5 & $`3 \times 3`$ positive-trace failure (Theorem 1):**
   - For all $`A, B \in \mathcal{H}_2`$ and every integer $`n \ge 0`$, weak majorization $`\lambda((A+B)^{2n}) \prec_w \lambda(R_{2n}(A, B))`$ holds unconditionally, with exact equality $`R_k(A, B) = (A+B)^k`$ at every degree $`k \ge 0`$ whenever $`AB = BA`$ (in any dimension).
   - For all noncommuting $`A, B \in \mathcal{H}_2`$ ($`AB \neq BA`$) and every odd degree $`2n + 1 \ge 5`$, weak majorization $`\lambda((A+B)^{2n+1}) \prec_w \lambda(R_{2n+1}(A, B))`$ holds **if and only if** $`\mathrm{tr}(A + B) \ge 0`$. In particular, Conjecture 5.5 holds on $`\mathcal{H}_2^{+}`$ for every $`k \ge 0`$, while every noncommuting pair with $`\mathrm{tr}(A + B) < 0`$ fails strictly in trace for all odd $`k \ge 5`$.
   - The single-trace threshold $`\mathrm{tr}(A + B) \ge 0`$ does **not** extend to dimension 3: for $`A = \mathrm{diag}(4, 0, -2)`$ and $`B = E_{23} + E_{32}`$, one has $`\mathrm{tr}(A + B) = 2 > 0`$, yet $`\mathrm{tr}(R_{2n+1}(A, B)) < \mathrm{tr}((A + B)^{2n+1})`$ for every $`n \ge 2`$ (exact gap $`-40`$ at $`k = 5`$; empirically, 18.17% of random $`3 \times 3`$ complex GUE pairs conditioned on $`\mathrm{tr}(A+B) \ge 0`$ fail at $`k = 5`$).
2. **Trace vs. weak-majorization separation for $`f^{(4)} > 0`$ (Proposition 2):**
   - For $`A = \sigma_z`$, $`B = \sigma_x`$, and $`f(x) = x^3 - 10x + \frac{1}{100}x^4`$ ($`f^{(4)} = \frac{6}{25} > 0`$), Kumar–Meka's trace inequality $`\mathrm{tr}(f(A+B)) = \frac{2}{25} < \frac{4}{25} = \mathrm{tr}(R_f(A, B))`$ holds strictly, yet $`\lambda_1(R_f(A, B)) = \frac{2}{25} + 6\sqrt{2} < \frac{1}{25} + 8\sqrt{2} = \lambda_1(f(A+B))`$.
3. **Strictly positive definite $`3 \times 3`$ obstruction to Zhang Proposition 5.1 & Theorem 5.3 eq. (5.1) (Theorem 3, Lemmas 5–6):**
   - An exact tridiagonal degenerate-top mechanism (Lemma 6) produces explicit strictly positive definite matrices $`A, B \in \mathcal{H}_3^{++}`$ with simple-spectrum sum $`H = A + B = \mathrm{diag}(6, \frac{299}{50}, 2)`$ and unique top spectral projection $`E_1 = E_{11}`$ satisfying $`\mathrm{Re}\,\mathrm{tr}(E_1 D_5) = -\frac{145562}{15625} < 0`$ and $`\mathrm{Re}\,\mathrm{tr}(E_1 D_6) = -\frac{649928561}{1250000} < 0`$.
   - This **directly obstructs Zhang's Proposition 5.1** (fixed $`H`$ eigenprojection Ky Fan reduction) and proves that neither $`D_5`$ (for nondecreasing $`f_j(H)`$) nor $`D_6`$ (for nondecreasing $`f_j(H^2)`$ on $`[0, \infty)`$, or equivalently nondecreasing $`g_j(H)`$ since $`H \succ 0`$) admits a double-commutator-plus-SOS decomposition of Zhang's Theorem 5.3 eq. (5.1) template, answering Zhang's Remark 5.6 in the negative.
   - Independently, 60-digit FLINT/Arb checks show that $`\mathrm{tr}(E_1 D_k) < 0`$ persists for $`k = 5, \dots, 10`$, yet weak majorization $`\lambda(H^k) \prec_w \lambda(R_k)`$ still holds strictly on this witness for all $`k = 5, \dots, 10`$. Thus Conjecture 5.5 on $`\mathcal{H}_n^{++}`$ remains open for $`n \ge 3`$ and $`k \ge 5`$.

## Repository Layout

```text
├── .github/workflows/verify.yml      # Unmodified upstream 5-kernel, 3-language CI + FLINT + Tectonic
├── .zenodo.json                      # Zenodo / DataCite / ORCID preprint metadata
├── CITATION.cff                      # Citation metadata (Concept DOI 10.5281/zenodo.24947323)
├── LICENSE                           # MIT (code / Lean) + CC BY 4.0 (manuscript)
├── REFERENCES.md                     # Primary-source verification record
├── paper/
│   ├── zhang-binomial-majorization-obstruction.tex
│   ├── references.bib
│   └── zhang-binomial-majorization-obstruction.pdf
├── lean/
│   ├── lean-toolchain                # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                 # autoImplicit = false
│   ├── lake-manifest.json            # Pinned Mathlib v4.36.0
│   ├── comparator.json               # All 9 theorems, enable_nanoda: true
│   ├── README.md                     # Five-minute audit guide
│   ├── INDEX.md                      # 1-to-1 PDF-to-Lean theorem map
│   ├── DEPARTURES.md                 # Representational notes (Bucket B = 0)
│   ├── Headline.lean                 # Wrapper-free raw-Mathlib showcase
│   ├── Statement.lean                # Proof-free specification of all 9 theorems
│   ├── Solution.lean                 # Zero-sorry proof exports
│   └── ZhangMajorization/
│       ├── Defs.lean
│       ├── QubitSpectrum.lean
│       ├── QubitBlochReduction.lean
│       ├── ZhangConj55.lean
│       ├── ZhangProp51Obstruction.lean
│       └── VerifyAxioms.lean
└── scripts/
    ├── pyproject.toml
    └── verify_flint.py               # 60-digit FLINT/Arb + exact SymPy cross-checks
```

## Five-Kernel, Three-Language Verification

Every numbered theorem, proposition, and lemma (`9` comparator-checked theorems plus `2` raw-Mathlib showcase theorems in [`lean/Headline.lean`](lean/Headline.lean)) is checked in unmodified upstream GitHub Actions across five independent Lean kernels in three languages:

1. **C++ official Lean kernel** inside `bwrap`-sandboxed `lake comparator`, `lake build --wfail`, `leanchecker`, and `leanchecker-paranoid`;
2. **Rust `nanoda_bin`** (`ammkrn/nanoda_lib`) inside sandboxed `lake comparator`;
3. **Rust `con-ron --verified`** (Aeneas-verified checker) on SHA-256-verified NDJSON proof exports;
4. **Lean `con-leche --verified`** (formally verified checker) on the same exports;
5. **Lean `lean4lean --fresh`** (`digama0/lean4lean`) replaying the full transitive closure of `Solution` and `Headline`.

Independently, `scripts/verify_flint.py` cross-checks all exact rational witnesses, symbolic identities, Table 1 weak-majorization margins for $`k = 3, \dots, 10`$ to 60-digit FLINT/Arb precision, and the $`20{,}000`$-sample $`3 \times 3`$ GUE empirical benchmark.

## Acknowledgments and Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across the five independent Lean 4 kernels listed above (modulo the representational conventions logged in [`lean/DEPARTURES.md`](lean/DEPARTURES.md), with `Bucket B = 0`), whose exact theorem statements can be audited directly in [`lean/ZhangMajorization/Defs.lean`](lean/ZhangMajorization/Defs.lean), [`lean/Statement.lean`](lean/Statement.lean), and [`lean/Headline.lean`](lean/Headline.lean).
