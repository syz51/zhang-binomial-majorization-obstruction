# Lean 4 Formalization Guide (`lean/README.md`)

This directory contains the self-contained Lean 4 (`leanprover/lean4:v4.36.0`, pinned Mathlib `v4.36.0`, `autoImplicit = false`) formalization of every numbered original theorem and lemma (Table A) and every known prerequisite / supporting example (Table B) in [`paper/zhang-binomial-majorization-obstruction.pdf`](../paper/zhang-binomial-majorization-obstruction.pdf). All Lean modules here are original to this work (zero third-party ported Lean files beyond Mathlib).

## Quick Five-Minute Audit Path

1. **[`Headline.lean`](Headline.lean):** Two flagship corollaries (`elementary_zhang_conj55_d2`, `elementary_zhang_3x3_spd_obstruction`) plus concrete non-vacuity witnesses, written **exclusively in raw Mathlib types** (`Matrix.IsHermitian`, `Matrix.PosDef`, `Matrix.trace`, `Matrix.IsHermitian.eigenvalues₀`, `Monotone`, `MonotoneOn`) with zero custom wrapper definitions.
2. **[`ZhangMajorization/Defs.lean`](ZhangMajorization/Defs.lean):** Minimal human-auditable definitions (`frobSq`, `symmBinomialOpC`, `weakMaj2`).
3. **[`Statement.lean`](Statement.lean):** Proof-free specification of all 4 original Table-A comparator-checked theorems (`by sorry`), matched bit-for-bit against [`Solution.lean`](Solution.lean) by [`comparator.json`](comparator.json).
4. **[`INDEX.md`](INDEX.md)** & **[`DEPARTURES.md`](DEPARTURES.md):** Two-table (Table A original vs. Table B completeness) 1-to-1 map from printed PDF numbers to Lean declarations and full representational notes (`Bucket B = 0`).

## Module Layout

| File | Role |
| :--- | :--- |
| `ZhangMajorization/Defs.lean` | Core definitions (`frobSq`, `symmBinomialOpC`, `weakMaj2`) |
| `ZhangMajorization/QubitSpectrum.lean` | Scalar Bloch-plane operator lift & convexity/concavity lemmas |
| `ZhangMajorization/QubitBlochReduction.lean` | Simultaneous unitary Bloch-plane reduction & exact `2 × 2` eigenvalue characterization |
| `ZhangMajorization/ZhangConj55.lean` | Table A Theorem 1(i)–(ii) plus Table B supporting checks (Remark 3, Example 4, commuting equality, all-`n` sufficiency) |
| `ZhangMajorization/ZhangProp51Obstruction.lean` | Table A Theorem 2 (`3 × 3` SPD obstruction) and Lemma 6 (tridiagonal mechanism), plus Table B Proposition 5 (Known; Zhang 2027, Lemma 2.3) |
| `ZhangMajorization/VerifyAxioms.lean` | `#print axioms` audit target (standard `[propext, Classical.choice, Quot.sound]` only) |

## Local Verification Commands

```bash
cd lean
lake exe cache get
lake build --wfail
lake env lean ZhangMajorization/VerifyAxioms.lean
lake env leanchecker Solution
lake env leanchecker Headline
```
