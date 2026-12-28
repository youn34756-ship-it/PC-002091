# PC-2091 · Critical-scale counting for rectangular boxes

**Full solution candidate for expert review.** For every dimension d ≥ 4, a sufficient rational approximation condition yields the volume and sign-symmetry terms with error O(M^(2d−2−1/5)/L) up to L = M^(d−2). The same condition gives the requested product-height bound for β = 1 + 1/(1000d), η = θ = 1/20 and τ = 1/5.

[Problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2091) · [Proof and condition (G)](submission/Proof.md) · [Main theorem](submission/PC2091.lean) · [Expanded definitions](statement.txt) · [Development](log.md) · [Technical trace](trace/tools.jsonl)

At each scale the forbidden numerators for simultaneous dyadic approximation are computed by a fixed rational algorithm. The lists are independent of the weights and the particular real ratios under test. Their construction uses rational versions of periodic exponential sums and a lattice test. The hypothesis holds for almost all ratios, with exceptional Hausdorff dimension at most d−1−1/(1000d). Testing the lists in large dimensions or at large scales is impractical. No assertion is made for every badly approximable ratio vector.

## Formal result

[BoxCount.pc2091](submission/PC2091.lean) assumes d = n+2 with n ≥ 2, positive coefficients and [condition (G)](submission/RationalCondition.lean). The distinguished coefficient b is placed first in the code and last in the main written argument. Every coordinate stores the pair of entries from the two vectors. The result includes both estimates, convergence of the sums and main terms, and the critical little-o remainder. [BoxCount.pc2091AlmostEverywhere](submission/PC2091.lean) quantifies over all positive rescalings and all complex Schwartz weights after choosing the ratios outside a null set. [arithmeticDimension](submission/ArithmeticDimension.lean) proves the dimension bound.

To obtain the volume constant, the proof takes two limits of the same smoothed tube integral. Disjoint graphs over rotated coordinates cover the cone except for a set of zero surface measure including the vertex. The Euclidean surface element is defined in charts. Its weight is verified against the determinant of the Gram matrix of the chart derivatives. The lattice height is checked against the row norm of the actual matrix product.

## Reproduce

Use Lean 4.35.0 and Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679 with the included manifest. Run from the project root. Python 3.10 or later suffices for the auxiliary checks.

```sh
lake build > replay.txt 2>&1
lake env lean Inspect.lean
python3 -I submission/check.py
python3 -I audit.py replay.txt
python3 -I audit.py
```

Start with a fresh project build directory. The audit checks theorem names and permitted axiom reports, and reads both saved logs by default. The [direct Lean log](check_output.txt) gives the module order and the finite evaluations reproduced in [log.md](log.md). The independent [Lake log](lake_output.txt) starts from a second empty project directory. Both builds use the same pinned dependency cache. Each covered all 214 modules and 675 theorem reports. The finite Python diagnostics check small Fourier sums, diagonal means, lattice candidates and weighted kernel inequalities. The formal conclusions come from the Lean proofs. This V6 problem has no official checking program and requires expert review.

## Guide to the proof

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
| [InfiniteExpansion](submission/InfiniteExpansion.lean) | Removal of the cutoff, both physical scale factors and uniform error |
| [ConeIntegral](submission/ConeIntegral.lean) | Identification by fiber integration over two wedges |
| [AreaIntegral](submission/AreaIntegral.lean) and [SurfaceSupport](submission/SurfaceSupport.lean) | Surface normalization, integrability, exceptional null set and geometry |
| [ArithmeticDimension](submission/ArithmeticDimension.lean) | Hausdorff dimension of the exceptional ratios |
| [BoxOrbit](submission/BoxOrbit.lean) | Matrix product, determinant and shortest nonzero row |
| [CriticalConstant](submission/CriticalConstant.lean) and [PC2091](submission/PC2091.lean) | Both leading coefficients, power saving, little-o limit and full theorem |

Appendices A–C of the [manuscript](submission/Proof.md) detail the analytical estimates used by Lean, the exact rational arithmetic and the surface density. The log retains earlier experiments with a different restriction (R). The submission and its formal claims use (G) throughout.

## References and tools

[Kim, Marklof and Welsh](https://arxiv.org/abs/2601.03209) provide the three-dimensional context. [Blomer and Li](https://arxiv.org/abs/2211.02469) treat random diagonal forms. The [broader Berry–Tabor question](https://openquantumproblems.com/p/M21) is outside this claim.

Tools used include OpenAI Codex (GPT-6), GitHub CLI, pdftotext, Lean, Mathlib and Python.
