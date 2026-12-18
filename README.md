# Higher-Order Binomial Majorization: Complete 2×2 Classification and a 3×3 Positive Definite Obstruction to Zhang's Decomposition Template

[![Verification](https://github.com/syz51/zhang-binomial-majorization-obstruction/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/zhang-binomial-majorization-obstruction/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24947323.svg)](https://doi.org/10.5281/zenodo.24947323) [![Hexagon](https://img.shields.io/badge/Hexagon-2612.03124-0969da.svg)](https://hexagonmath.org/2612.03124) [![License: MIT / CC BY 4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/zhang-binomial-majorization-obstruction.pdf)** · **Hexagon:** [hexagon:2612.03124](https://hexagonmath.org/2612.03124) · [Zenodo Preprint (`v1.1.0`)](https://doi.org/10.5281/zenodo.24947323) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/Statement.lean`](lean/Statement.lean)), and 60-digit FLINT/Arb + exact SymPy verification suite settling Conjecture 5.5 in dimension 2 and answering Remark 5.6 of Teng Zhang (*Linear Algebra Appl.* **755**, 2027, 42–57, `arXiv:2601.07286`), while sharpening and separating results of Ravi Kumar & Raghu Meka (`arXiv:2611.33774`).

> **Companion-split provenance:** This focused short note is Paper 2 of 3 journal-ready papers separated from the earlier multi-part archival compendium [`syz51/matrix-multinomial-majorization-ncsos`](https://github.com/syz51/matrix-multinomial-majorization-ncsos) (`v1.1.0`, Zenodo Concept DOI [`10.5281/zenodo.24864983`](https://doi.org/10.5281/zenodo.24864983), Palomar [`PALOMAR-2026-12-06-000007`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000007&version=1)), alongside companion papers [`syz51/matrix-multinomial-schatten-majorization`](https://github.com/syz51/matrix-multinomial-schatten-majorization) and [`syz51/accretive-matrix-powers-jordan-ncsos`](https://github.com/syz51/accretive-matrix-powers-jordan-ncsos).

## Main Results

Let $`A, B \in \mathcal{H}_n`$ be Hermitian matrices, $`H := A + B`$, $`X := A - B`$, and let

$$
R_k(A, B) := \frac{1}{2}\sum_{p=0}^k \binom{k}{p}\bigl(A^p B^{k-p} + B^{k-p} A^p\bigr), \qquad D_k := R_k(A, B) - H^k.
$$

1. **Complete $`2 \times 2`$ classification for Zhang's Conjecture 5.5 (Theorem 1):**
   - **Even degrees (Theorem 1(i)):** For all $`A, B \in \mathcal{H}_2`$ and every integer $`n \ge 0`$, weak majorization $`\lambda((A+B)^{2n}) \prec_w \lambda(R_{2n}(A, B))`$ holds unconditionally.
   - **Odd degrees (Theorem 1(ii)):** For all noncommuting $`A, B \in \mathcal{H}_2`$ ($`AB \neq BA`$) and every odd degree $`2n + 1 \ge 5`$, weak majorization $`\lambda((A+B)^{2n+1}) \prec_w \lambda(R_{2n+1}(A, B))`$ holds **if and only if** $`\mathrm{tr}(A + B) \ge 0`$, and whenever $`\mathrm{tr}(A + B) < 0`$, weak majorization fails strictly in trace. In particular, Conjecture 5.5 holds on $`\mathcal{H}_2^{+}`$ for every $`k \ge 0`$.
   - *Supporting remarks in Section 2 (Remark 3 & Example 4, Table B):* The single-trace threshold $`\mathrm{tr}(A + B) \ge 0`$ does not extend to dimension 3 (both via an explicit block example with exact gap $`-40`$ at $`k = 5`$ and empirically across 18.17% of random $`3 \times 3`$ complex GUE pairs conditioned on $`\mathrm{tr}(A + B) \ge 0`$), and Kumar–Meka's $`f^{(4)} > 0`$ trace inequality does not lift to weak majorization even on $`2 \times 2`$ Pauli matrices.
2. **Strictly positive definite $`3 \times 3`$ obstruction to Zhang Proposition 5.1 & Theorem 5.3 eq. (5.1) (Theorem 2 & Lemma 6):**
   - An exact tridiagonal degenerate-top mechanism (Lemma 6) produces explicit strictly positive definite matrices $`A, B \in \mathcal{H}_3^{++}`$ with simple-spectrum sum $`H = A + B = \mathrm{diag}(6, \frac{299}{50}, 2)`$ and unique top spectral projection $`E_1 = E_{11}`$ satisfying $`\mathrm{Re}\,\mathrm{tr}(E_1 D_5) = -\frac{145562}{15625} < 0`$ and $`\mathrm{Re}\,\mathrm{tr}(E_1 D_6) = -\frac{649928561}{1250000} < 0`$.
   - This **directly obstructs Zhang's Proposition 5.1** (fixed $`H`$ eigenprojection Ky Fan reduction) and proves that neither $`D_5`$ (for nondecreasing $`f_j(H)`$) nor $`D_6`$ (for nondecreasing $`f_j(H^2)`$ on $`[0, \infty)`$, or equivalently nondecreasing $`g_j(H)`$ since $`H \succ 0`$) admits a double-commutator-plus-SOS decomposition of Zhang's Theorem 5.3 eq. (5.1) template, answering Zhang's Remark 5.6 in the negative.
   - Independently, 60-digit FLINT/Arb checks (Table 1) show that $`\mathrm{tr}(E_1 D_k) < 0`$ persists for $`k = 5, \dots, 10`$, yet weak majorization $`\lambda(H^k) \prec_w \lambda(R_k)`$ still holds strictly on this witness for all $`k = 5, \dots, 10`$. Thus Conjecture 5.5 on $`\mathcal{H}_n^{++}`$ remains open for $`n \ge 3`$ and $`k \ge 5`$.

## Repository Layout

```text
├── .github/workflows/
│   ├── verify.yml                    # Path-filtered 5-kernel, 3-language Lean 4 CI
│   └── verify-paper-flint.yml        # Path-filtered 60-digit FLINT/SymPy + Tectonic PDF CI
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
│   ├── comparator.json               # All 4 original Table-A theorems, enable_nanoda: true
│   ├── README.md                     # Five-minute audit guide
│   ├── INDEX.md                      # Two-table (Table A original / Table B completeness) map
│   ├── DEPARTURES.md                 # Representational notes (Bucket B = 0)
│   ├── Headline.lean                 # Wrapper-free raw-Mathlib showcase
│   ├── Statement.lean                # Proof-free specification of all 4 original Table-A theorems
│   ├── Solution.lean                 # Zero-sorry proof exports (Table A + Table B)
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

All **4** original Table-A theorems in [`lean/Statement.lean`](lean/Statement.lean) / [`lean/comparator.json`](lean/comparator.json) are checked in clean, unmodified upstream GitHub Actions across all five independent Lean kernels in three languages; the **2** raw-Mathlib showcase theorems in [`lean/Headline.lean`](lean/Headline.lean) and **5** Table-B completeness declarations in [`lean/Solution.lean`](lean/Solution.lean) (all original Lean 4 modules with zero third-party ported Lean files beyond Mathlib) are checked by the official C++ kernel (`lake build --wfail`, `leanchecker`, `leanchecker-paranoid`), pure-Lean `lean4lean --fresh`, and automated standard-axiom auditing (`VerifyAxioms.lean`):

1. **C++ official Lean kernel** inside `bwrap`-sandboxed `lake comparator`, `lake build --wfail`, `leanchecker`, and `leanchecker-paranoid`;
2. **Rust `nanoda_bin`** (`ammkrn/nanoda_lib`) inside sandboxed `lake comparator`;
3. **Rust `con-ron --verified`** (Aeneas-verified checker) on SHA-256-verified NDJSON proof exports;
4. **Lean `con-leche --verified`** (formally verified checker) on the same exports;
5. **Lean `lean4lean --fresh`** (`digama0/lean4lean`) replaying the full transitive closure of `Solution` and `Headline`.

Independently, `scripts/verify_flint.py` cross-checks all exact rational witnesses, symbolic identities, Table 1 weak-majorization margins for $`k = 3, \dots, 10`$ to 60-digit FLINT/Arb precision, and the $`20{,}000`$-sample $`3 \times 3`$ GUE empirical benchmark.

## Acknowledgments and Transparency Disclosure

I am an independent researcher who built and ran the AI-assisted research and formal-verification workflow (Gemini 4 Neon via Antigravity), and I take sole responsibility for this release and its verification pipeline. Large-language-model agents carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. I did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every original numbered result (Table A) directly from standard Mathlib definitions across the five independent Lean 4 kernels in three programming languages listed above, and of all Table-B completeness declarations in [`lean/Solution.lean`](lean/Solution.lean) across the C++ and pure-Lean kernels (modulo the representational conventions logged in [`lean/DEPARTURES.md`](lean/DEPARTURES.md), with `Bucket B = 0`), whose exact theorem statements and definitions can be audited directly in [`lean/Headline.lean`](lean/Headline.lean), [`lean/Statement.lean`](lean/Statement.lean), and [`lean/ZhangMajorization/Defs.lean`](lean/ZhangMajorization/Defs.lean).

## License and Citation

- Code, Lean 4 formalization, and verification scripts: **MIT License** ([`LICENSE`](LICENSE)).
- Manuscript text (`paper/`): **CC BY 4.0** ([`LICENSE`](LICENSE)).
- Citation metadata: [`CITATION.cff`](CITATION.cff).
