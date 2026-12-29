# PC-2091 · Critical-scale counting and escape of mass for rectangular boxes

**Sufficient arithmetic condition.** Let $D=d-1$ and $R=2^{10000d^2}$. For every $s\ge0$ require $\|R^s r-p\|_\infty\le 1$ for some integer numerator $p$ in the [finite set $C_s$](submission/ExplicitFamily.md#a-sufficient-condition-in-terms-of-finite-sets-of-numerators). The [directTest theorem](submission/BoxFamily/Criterion.lean) proves both estimates for positive ratios satisfying this condition.

**Explicit family.** For each $d\ge4$ and every binary sequence, the [construction](submission/ExplicitFamily.md) gives positive ratios satisfying (G), with individual and simultaneous bad-approximation bounds. Distinct sequences give distinct vectors. Taking all bits zero specifies one vector per dimension. Both estimates below hold for **every** sequence and every common positive rescaling. See [PCBoxes.answer, family and oneExample](submission/BoxFamily/Criterion.lean).

The construction uses finite numerator lists and is computationally impractical. It proves that an explicit subclass of badly approximable vectors satisfies (G). Whether a standard bad-approximation condition alone suffices remains open here.

**Almost-everywhere result.** In every dimension $d\ge4$, both conclusions below hold for Lebesgue-almost every positive ratio vector $r=(x_j/x_d)_{j<d}$. One exceptional set of Hausdorff dimension at most $d-1-1/(1000d)$ works for all positive rescalings and all fixed Schwartz weights.

- **Count.** The cone and sign-symmetry terms have a combined absolute error $O_{x,F,\psi}(M^{2d-2-1/5}/L)$ uniformly over real $1\le L\le M^{d-2}$. At mean spacing the error is $O_{x,F,\psi}(M^{d-1/5})$.
- **Escape of mass.** The two-sided product-height moment divided by $L$ is $O_x(1+M^{d-2-1/5}/L)$ uniformly over $1\le L\le M^{d-2+1/20}$, with $\beta=1+1/(1000d)$ and lower cutoff $M^{-21/20}$.

**Scope of the revision.** The [review of #11521](https://github.com/OpenRSI-Foundation/physics-commons/issues/11521#issuecomment-8165455972) requested a concrete class and a literature comparison. The [new theorem](submission/ExplicitFamily.md) supplements the almost-everywhere result. [Section 1](submission/Proof.md#relation-to-earlier-results) distinguishes the uniform real-window estimate and the longer height-moment range from prior pair-correlation estimates.

[Problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2091) · [Proof and condition (G)](submission/Proof.md) · [Main theorem](submission/PC2091.lean) · [Expanded definitions](statement.txt) · [Development](log.md) · [Technical trace](trace/tools.jsonl)

## Formal result

For the deterministic statement start with [Criterion](submission/BoxFamily/Criterion.lean). [Explicit](submission/BoxFamily/Explicit.lean) builds paths, [Limits](submission/BoxFamily/Limits.lean) proves (G) and the one-coordinate bounds, [Addresses](submission/BoxFamily/Addresses.lean) proves integrality and injectivity and [Together](submission/BoxFamily/Together.lean) proves simultaneous bad approximability. These theorems apply the original conditional result directly.

For the metric statement see [BoxCount.pc2091Metric](Metric.lean). This corollary states both estimates outside one null set with an explicit dimension bound. The statement has no (G) hypothesis. The original [BoxCount.pc2091AlmostEverywhere](submission/PC2091.lean) gives the almost-everywhere conclusion without specifying a dimension bound. With $d=n+2$ and $n\ge2$, for each positive $r$ outside that set the corollary gives `boxResult` for every $b=x_d>0$. This includes [the height bound](submission/EscapeTheorem.lean), summability, the geometric interpretation of both leading terms, [the uniform counting error and the critical limit](submission/CriticalConstant.lean). The constants may depend on the coefficients and, in the count, on the two weights. Lean places $b$ first and pairs the two entries of each coordinate. See [the expanded definitions](statement.txt).

The conditional lemma [BoxCount.pc2091](submission/PC2091.lean) proves the two estimates under (G). [arithmeticFull](submission/RationalCondition.lean) removes that hypothesis almost everywhere and [arithmeticDimension](submission/ArithmeticDimension.lean) bounds the dimension of its exceptional set. The proof uses rational approximations to periodic sums and lattice heights. Enumeration at large scales is impractical. Section 4 also gives a direct measure argument on paper.

To obtain the volume constant, the proof takes two limits of the same smoothed tube integral. Disjoint graphs over rotated coordinates cover the cone except for a set of zero surface measure including the vertex. The Euclidean surface element is defined in charts. Its weight is verified against the determinant of the Gram matrix of the chart derivatives. The lattice height is checked against the row norm of the actual matrix product.

## Reproduce

Use Lean 4.35.0 and Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679 with the included manifest. Run from the project root. Python 3.10 or later suffices for the auxiliary checks.

```sh
lake build > replay.txt 2>&1
lake env lean Inspect.lean
lake env lean Metric.lean
python3 -I submission/check.py
python3 -I audit.py --joint > Joint.lean
lake env lean Joint.lean > joint.txt
python3 -I audit.py replay.txt joint.txt
python3 -I audit.py
```

The base library has 214 modules with 675 theorem reports. The explicit construction adds 11 modules with 67 theorem reports. [Metric.lean](Metric.lean) remains a separate client. The generated Joint.lean imports all library modules together. For a clean reproduction start with an empty project build directory and the pinned dependencies.

The default audit reads the [direct base reports](direct-axioms.txt), [direct construction reports](explicit-direct.txt) and [Lake build](explicit-lake.txt). It checks the two [saved reports](metric_output.txt) for the metric corollary separately. Earlier logs are historical records.

The finite Python diagnostics check small Fourier sums, diagonal means, lattice candidates and weighted kernel inequalities. The formal conclusions come from the Lean proofs. This V6 problem has no official checking program and requires expert review.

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
| [CriticalConstant](submission/CriticalConstant.lean) and [PC2091](submission/PC2091.lean) | Both leading coefficients, power saving, little-o limit and almost-everywhere theorem |

Appendices A–C of the [manuscript](submission/Proof.md) detail the analytical estimates used by Lean, the exact rational arithmetic and the surface density. The log retains earlier experiments with a different restriction (R). The Lean proof uses (G) as an intermediate condition.

## References and tools

[Kim, Marklof and Welsh](https://arxiv.org/pdf/2601.03209) give the three-dimensional height estimate (Theorem 1.3) and describe VanderKam’s results for flat tori (§1.1). [Blomer and Li](https://arxiv.org/pdf/2211.02469) already give power-saving mean-square estimates and almost-everywhere pair correlation for diagonal forms (Theorems 2 and 5, §3). The [broader Berry–Tabor question](https://openquantumproblems.com/p/M21) is outside this claim.

Tools used include OpenAI Codex (GPT-6), GitHub CLI, pdftotext, Lean, Mathlib and Python.
