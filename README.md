# PC-2091 · Critical-scale counting for rectangular boxes

**Full solution candidate for expert review.** For every dimension d ≥ 4, a sufficient rational approximation condition yields the volume and sign-symmetry terms with error O(M^(2d−2−1/5)/L) up to L = M^(d−2). The same condition gives the requested product-height bound for β = 1 + 1/(1000d), η = θ = 1/20 and τ = 1/5.

[Problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2091) · [Proof and condition (R)](submission/Proof.md) · [Verification log](check_output.txt) · [Development](log.md) · [Technical trace](trace/tools.jsonl)

Condition (R) excludes simultaneous approximations within 1/q from a precisely specified list of rationals with short time-bounded descriptions. The exception has Hausdorff codimension at least 1/(1000d). Section 1 gives an algorithm constructing computable examples. The condition excludes algebraic ratios among the normalized coordinates and costs far too much to test at large scales. The argument does not establish sufficiency of ordinary bad approximability.

## Verification

Use Lean 4.35.0 with Mathlib pinned by lakefile.toml, and Python 3.10 or newer.

```sh
lake build
python -I submission/check.py
```

The 43 audited statements use a common [Mathlib import module](submission/BoxImports.lean). The recorded run uses a fresh directory with the pinned dependency cache. Every theorem prints its dependencies. The Python checks compare small Fourier sums, diagonal means, lattice candidates and weighted kernel inequalities. They do not test an asymptotic claim.

| Lean module | Scope |
|---|---|
| [Frequencies](submission/Frequencies.lean) | Factorization, multiplicity control, frequency grouping and overlap bounds |
| [Height](submission/Height.lean) | Row normalization, denominators, union cost, short interval inequality |
| [Schur](submission/Schur.lean) | Finite weighted kernel estimate and covariance summation |
| [Integral](submission/Integral.lean) | Integral kernel estimate using Fubini under the stated integrability and marginal hypotheses |
| [Prefixes](submission/Prefixes.lean) | Dyadic tree prefix bound and variance aggregation |
| [Compression](submission/Compression.lean) | Counting, encoding by rank for a supplied enumeration, pointwise transfer and exponent margins |
| [Assembly](submission/Assembly.lean) | Summation by parts, variation estimate and error combination |
| [Descriptions](submission/Descriptions.lean) | Exact count of binary words through the cutoff, geometric cost |
| [Avoidance](submission/Avoidance.lean) | Full Lebesgue measure for the approximation condition for any fixed decoder |
| [DyadicCodes](submission/DyadicCodes.lean) | Half-open cell selection and rank represented by a fixed prefix and padded bits |
| [RankMargin](submission/RankMargin.lean) | Exact integer bit budget, including fixed overhead |
| [Pointwise](submission/Pointwise.lean) | Eventual pointwise estimate for scores given the decoder, list-size and approximation hypotheses |

Lean verifies these components. The analytic and computational arguments that connect them, including Fourier and Poisson summation, the measurable bad sets, their effective enumeration, the coding model and the final asymptotic theorem, are in the written proof. There is no official automatic checker for this expert problem.

## References and tools

[Kim, Marklof and Welsh](https://arxiv.org/abs/2601.03209) provide the three-dimensional context. [Blomer and Li](https://arxiv.org/abs/2211.02469) treat random diagonal forms. The [broader Berry–Tabor question](https://openquantumproblems.com/p/M21) is outside this claim.

Tools used include OpenAI Codex (GPT-6), GitHub CLI, pdftotext, Lean, Mathlib and Python.
