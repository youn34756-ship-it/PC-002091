# PC-2091 · Critical-scale counting for rectangular boxes

**Full solution candidate for expert review.** For every dimension d ≥ 4, a sufficient rational approximation condition yields the volume and sign-symmetry terms with error O(M^(2d−2−1/5)/L) up to L = M^(d−2). The same condition gives the requested product-height bound for β = 1 + 1/(1000d), η = θ = 1/20 and τ = 1/5.

[Problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2091) · [Proof and condition (R)](submission/Proof.md) · [Verification log](check_output.txt) · [Development](log.md) · [Technical trace](trace/tools.jsonl)

Condition (R) excludes simultaneous approximations within 1/q from a precisely specified list of rationals with short time-bounded descriptions. The exception has Hausdorff codimension at least 1/(1000d). Section 1 gives an algorithm constructing computable examples. The condition excludes algebraic ratios among the normalized coordinates and costs far too much to test at large scales. The argument does not establish sufficiency of ordinary bad approximability.

## Formal result

The [arithmetic appendix](submission/Proof.md#appendix-an-explicit-arithmetic-alternative-and-the-escape-estimate) specifies an alternative condition (G) by finite integer and rational computations. [rectangularEscape](submission/RationalCondition.lean) proves the companion estimate in Lean under (G). The condition has full measure. [escapeForRatios](submission/EscapeTheorem.lean) gives the metric version. [physicalCount](submission/PhysicalCount.lean) proves the count with the full sign contribution and a truncated oscillatory integral for the volume term. The identification of its limiting coefficient with the stated surface integral is still a written argument.

## Verification

Use Lean 4.35.0 with Mathlib pinned by lakefile.toml, and Python 3.10 or newer.

```sh
lake build
python -I submission/check.py
```

There are 553 audited theorems across 173 Lean modules, including the import modules. The direct log includes successive extensions of the isolated build. A separate Lake build started in a fresh directory with the pinned dependency cache and was extended by the final eight modules. Every theorem prints its dependencies. The Python checks compare small Fourier sums, diagonal means, lattice candidates and weighted kernel inequalities. They do not test an asymptotic claim.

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
| [PeriodicEstimates](submission/PeriodicEstimates.lean) | Uniform periodic bounds for both tests and their time reversals |
| [Shortest](submission/Shortest.lean) and [HeightMoments](submission/HeightMoments.lean) | Realization by a lattice row, tail and moment estimates |
| [OneRatio](submission/OneRatio.lean) | Fourier expansion and the integrated bound for a centered factor |
| [TwoRanges](submission/TwoRanges.lean) | Lebesgue cube bounds for early times, interval variance and the mesh prefix majorant |
| [DyadicTail](submission/DyadicTail.lean) and [BadCount](submission/BadCount.lean) | Exceptional volume over all products and packing of the bad cells |
| [GridStability](submission/GridStability.lean) | Uniform control of the score when moving by one mesh unit |
| [AllEndpoints](submission/AllEndpoints.lean) | Pointwise test bounds up to every real endpoint conditional on the rational algorithm and decoder |
| [Enumeration](submission/Enumeration.lean) | Executable lexicographic enumeration given a rational score evaluator, with an exact integer cutoff and rank-transfer theorem |
| [ProgramAccuracy](submission/ProgramAccuracy.lean) | Uniform error propagation for quadrature, products and maxima |
| [HeightRoutine](submission/HeightRoutine.lean) and [TrigRoutine](submission/TrigRoutine.lean) | Certified rational evaluation of both types of test |
| [Evaluator](submission/Evaluator.lean) and [ArithmeticRanks](submission/ArithmeticRanks.lean) | Executable rational scores, direct rank access and all real endpoints |
| [FlowRows](submission/FlowRows.lean) and [EscapeIntegral](submission/EscapeIntegral.lean) | Actual shortest physical rows and the integral over both signs |
| [RationalCondition](submission/RationalCondition.lean) | Full measure of (G) and the companion estimate under this arithmetic condition |
| [SchwartzPrimitive](submission/SchwartzPrimitive.lean) | Uniform centered primitive for arbitrary Schwartz weights under (G) |
| [CountReduction](submission/CountReduction.lean) | Fourier inversion, tail, integration by parts and overlap with the center |
| [Quadrature](submission/Quadrature.lean) and [CentralTheta](submission/CentralTheta.lean) | High-order quadrature by repeated translation of the unit cell |
| [SignAsymptotic](submission/SignAsymptotic.lean) | Full sign-graph integrals, counting the common lattice sites just once |
| [PhysicalCount](submission/PhysicalCount.lean) | Real scales, original coefficients and weights, volume integral at a finite cutoff |
| [OscillatoryDecay](submission/OscillatoryDecay.lean) | Power decay by differencing the autocorrelation integral |

The [appendix](submission/Proof.md#appendix-lebesgue-measure-proof-of-the-two-time-estimates-in-lean) explains the direct Fourier argument used in Lean. The [counting appendix](submission/Proof.md#appendix-truncated-counting-formula-in-lean) specifies the exact error and outstanding density argument. The time-bounded simulation for (R) is a separate open formalization task. There is no official automatic checker for this expert problem.

## References and tools

[Kim, Marklof and Welsh](https://arxiv.org/abs/2601.03209) provide the three-dimensional context. [Blomer and Li](https://arxiv.org/abs/2211.02469) treat random diagonal forms. The [broader Berry–Tabor question](https://openquantumproblems.com/p/M21) is outside this claim.

Tools used include OpenAI Codex (GPT-6), GitHub CLI, pdftotext, Lean, Mathlib and Python.
