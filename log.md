# Research log · PC-2091

## Review of the explicit construction

29 December 2026 UTC. Independent AI review of the explicit construction identified a small-scale issue in the written Fourier estimate. We now use the factor involving 1 + log N, specify the asymptotic range and justify the Lipschitz bound before taking the supremum. The underlying Lean estimates already used that factor.

The review also prompted a finite-level statement. Condition (F) takes one finite word per level. No compatible infinite sequence is assumed. PCBoxes.allLevels proves that the construction satisfies it, PCBoxes.effective gives the uniform start k ≥ w max(H,A) for exclusion, and PCBoxes.directTest derives both conclusions directly. The supplementary document distinguishes a computable path from an arbitrary infinite sequence. The independent reviewer checked the revised statements again.

The revision reused the compiled dependencies of the unchanged modules. The direct and Lake checks of the joint import agree on 675 base and 67 construction theorem reports. The printed definitions agree with statement.txt. The separate metric client and finite diagnostics passed. A local Lean kernel replay checked 2,114 declarations from 226 project modules over 36 external imports. These checks do not constitute an official verdict.

## Explicit family for 11521

29 December 2026 UTC. The earlier revision below concerned the almost-everywhere theorem. The present extension addresses the option of supplying a concrete class in the [review of #11521](https://github.com/OpenRSI-Foundation/physics-commons/issues/11521#issuecomment-8165455972).

- Derived a uniform upper bound for the number of rational centers in each block using only the list cutoff. With a finite sum over future levels, a retained parent admits at least two distinct children. The recursion needs no knowledge of an infinite continuation. The classical simultaneous and coordinatewise inequalities are additional properties of the constructed family. They are not claimed sufficient on their own.
- Added a simultaneous rational exclusion to the initial coordinatewise construction. A pigeonhole argument on the fractional parts of linear forms puts all nearby rationals of small denominator on one hyperplane. Shifting into an appropriate orthant keeps a whole grid away from that plane. See [the written proof](submission/ExplicitFamily.md) and [the formal statement](submission/BoxFamily/Criterion.lean). Checked the standard definition in [Broderick et al., (1.3)](https://arxiv.org/pdf/1106.1621#page=1).
- Checked both the uniform individual bounds and the dimension-dependent simultaneous exponent. Proved that every binary sequence yields a vector, different sequences give different vectors, the all-zero choice satisfies (G), and the original conditional theorem applies for all positive scalings. The finite-check lemmas replace infinite numerator searches with nearest-integer tests at the permitted denominators. The exact comparison procedure is described on paper. The file uses real-valued objects in Lean and has no numerical runtime claim.
- Kept the 214 original library modules intact. Added 11 modules under submission/BoxFamily. Listed all new module roots in Lake after the first configuration omitted intermediate imports. Checked the new files with Lean directly against the earlier library and prepared the combined Lake and joint-import checks. The base and extension reports are counted separately by audit.py. The independent direct and Lake joint imports agreed on all 675 base and 64 extra theorem reports. A further local Lean kernel replay checked 2,106 declarations from 226 project modules, including the separate metric client, over 36 external imports. This replay checked project declarations over the installed dependencies. It was not an official checker run.

## Revision for 11521

29 December 2026 UTC. In response to [the review](https://github.com/OpenRSI-Foundation/physics-commons/issues/11521#issuecomment-8165455972), the claim is now a quantitative almost-everywhere partial result for both questions. Earlier entries describe intermediate hypotheses. In particular the 26 December comment about algebraic ratios is not a result about (G).

- Compared the task with the expanded Lean definitions, checked the common exceptional set, the two ranges of real windows, the power saving and the shortest-row normalization. The paper now also explains the direct summable-volume argument separately from the Lean route.
- Read [Kim, Marklof and Welsh](https://arxiv.org/pdf/2601.03209), especially their account of VanderKam in §1.1 and their Theorem 1.3, and [Blomer and Li](https://arxiv.org/pdf/2211.02469), Theorems 2 and 5 and §3. Section 1 now identifies the previous quantitative result as well as the differences in test functions, scale uniformity and height moments.
- Compared the original 214 library sources with the previous builds, recompiled PC2091.lean and checked the output of Inspect.lean against statement.txt. Added [Metric.lean](Metric.lean) to state the common null set, its dimension bound and the two estimates together. Checked this corollary against both existing library builds and replayed it with leanchecker. See [the separate output](metric_output.txt). The original audit counts do not include this client file.
- An additional joint import exposed a collision between a standalone lemma in Assembly and a definition in MeanSpacing, both called BoxCount.critical. Assembly is outside the imports of PC2091. Renamed only that lemma and its axiom query to criticalScaleCancellation. The proof terms and the public theorem statements are unchanged. Recompiled Assembly, imported all 214 modules together and recorded fresh axiom reports. Repeated the Lake build using its cache for unchanged files and checked Metric.lean again. The original build logs are retained as historical records.
- Ran the updated audit and the finite Python tests. The two logs each cover 675 library theorems. Both checks of the corollary report only propext, Classical.choice and Quot.sound. These are local checks. The problem is subject to expert review.

## Original development

UTC, 26 December 2026. [Technical trace](trace/tools.jsonl) consists of selected tool inputs and outputs. Some code excerpts use session-local helpers. The final files and compilation log are supplied for direct verification.

- 19:53–19:55. Checked the question and prior submissions and read the three-dimensional source. Identified the need for a bound on the entire weighted time range, including the sign-symmetry term. Chose to normalize one coordinate and integrate over the other ratios.
- 19:56. Derived a two-frequency kernel estimate from its row and column integrals. First attempts to expand the products of finite sums in Lean failed. Changed the division rewriting and specified the outer factor. Used dyadic subintervals for uniform control of prefixes.
- 19:57–19:58. Developed the description-length criterion, rank bound and exponent margins. Made the enumeration an explicit argument. Checked previous metric results and formalized the lattice, divisor and variation calculations.
- 19:59–20:00. Wrote the hypothesis and its scope, including the exclusion of algebraic ratios. Added the integral version of the kernel estimate. Corrected a pointwise function sum before applying Fubini. Wrote the time estimates and the enumeration procedure with error margins.
- 20:01. Completed the height estimate, Schwartz transfer and Poisson calculation. Ran the finite diagnostics. Started clean compilation with pinned Mathlib and rechecked the problem references.
- 20:02–20:04. Repeated the duplicate search with padded and unpadded identifiers. Clean replay passed for seven Lean modules and 30 theorem reports. The Python checks also passed.

## 27 December 2026, 19:14–19:19 UTC

- Checked the task, its identical task.md and its V6 instructions at package revision 9109ff33bb3e8ef87269d0188ba0075fe0f8a097. The contribution index showed no PC-2091 submission. The GitHub search also returned a different problem with the matching issue number.
- Proved full measure for each fixed decoder. Counted binary inputs by length, covered each forbidden set by a product of intervals and summed the resulting geometric series. Applied the first Borel–Cantelli lemma. This does not assert a single full-measure set for all possible decoders simultaneously.
- Made the dyadic corner and the rank word explicit. Controlled the integer division loss in the code budget. The transfer uses a fixed header followed by a zero-padded rank taking the remaining bits, including any leading zeros. The program can interpret all trailing bits as a binary natural. The first floor proof needed both orders of multiplication inside the floor. The repair keeps both versions available.
- The first Lake build reported advisory warnings about legacy imports. Moved the Mathlib imports to one public module. Replayed lake build and direct lean -j4 -o NAME.olean NAME.lean in dependency order, then python3 -I check.py. All 43 theorem reports used only standard axioms and all finite tests passed.
- Still open in Lean are the actual decoding algorithm with a time bound, the score estimates, the Fourier and Poisson steps, and the two asymptotic conclusions. Kept the work private.

## 27 December 2026, 19:20–19:53 UTC and 28 December 2026, 00:36–00:48 UTC

- Checked the pinned instructions and V6 manual review notes. The new research-thread index and accepted-results list gave no PC-2091 entry. The official status snapshot for 00:39 UTC on 28 December still reported free. The issue search hit an unrelated problem numbered PC-716.
- Developed 66 additional local Lean modules, including import modules. Established the uniform test estimates, with integer multiplicities and the shortest lattice row proved separately. Used capped moments to handle the lattice tail and finite differences to control Fourier coefficients. The initial audit generator missed theorem names because of a regular-expression escape. Corrected it and compared every theorem name to the emitted reports.
- Proved the integrated Fourier estimate on bounded intervals by tiling the sampled transform. Incorporated the estimate into cube variance by removing one factor at a time. Repaired a mismatch between a pointwise square and a curried integrand by giving the continuous function an explicit type. Verified the short-time estimate and control of every dyadic prefix.
- Counted a larger finite family allowing independent reversals. Derived the volume tail, packing, grid variation, and extension to arbitrary endpoints. Corrected a collision with an earlier cutoff definition and the coercions used in the grid length proof.
- In separate fresh directories, replayed the modules in order with lean -j4 -o NAME.olean NAME.lean, and ran lake build with the pinned Mathlib cache (3317 jobs). The runs finished without warnings. All 258 theorem names matched their reports. The only dependencies on axioms were from propext, Classical.choice and Quot.sound. Both runs of python3 -I check.py passed the finite diagnostics. The retained technical trace includes selected proof edits, compiler responses and the final direct run.
- The transfer still requires an accurate rational evaluator, exact enumeration and a decoder reading the ranks within the prescribed budget. No formal end-to-end count or escape estimate yet. The manuscript appendix describes the new argument and its limits. Kept private.

## 28 December 2026, 00:49–00:51 UTC

- Proved the fourth-root identity for the integer threshold. Implemented the filtered enumeration in Lean. Sorting directly through the Pi lexicographic order failed to compile because the instance was noncomputable. Sorting by the injective coordinate list gives an executable comparison. Proved exact membership and absence of duplicates and incorporated this construction into enumeratedEndpoints.
- Extended both isolated builds by two modules. Lake completed 3319 jobs. The direct run audited 264 of 264 theorems with the same three standard axioms permitted. The finite diagnostics passed. To replay the two extra evaluations, put the following in Exercise.lean in the project root and run lake env lean Exercise.lean after lake build.

```lean
import Enumeration
open BoxCount
#eval (List.range 6).map (thresholdInt 2)
#eval (markList (n:=2) 1 (fun _ p => (p 0+p 2:ℤ)) 1).map List.ofFn
```

The toy evaluator checks ordering and threshold inclusion only. The uniform numerical error bound and machine implementation remain open.

## 28 December 2026, 01:21–01:44 UTC

- Rechecked the official task, matching task.md, and V6 expert review instructions. The current join instructions matched the local 28 December copy. The accepted-results index, thread graph and contribution data gave no PC-2091 match. The issue with number 2091 concerned PC-716. The 01:40 UTC status snapshot recorded PC-2091 as free.
- Proved left-sum error bounds for continuous vector-valued functions, then propagated rational sample errors through products, means, absolute values, prefix integrals and the finite maximum. Replaced the analytic type bounds of the finite family by exact integer roots. The new implementation uses integer and rational operations only.
- Evaluated the squared inverse shortest row by exact arithmetic. For the phase, used the integral for arctangent at one to approximate pi and a contractive approximation for a small rotation. Verified the complex power error with the finite product bound. The first evaluation of a large-degree root took excessive time. Stopped that test, implemented digit-by-digit integer roots using the input bit length and proved agreement with Nat.nthRoot. Rebuilt the affected modules and reran the evaluations.
- Constructed a direct decoder for the ranked outputs of the evaluator. Verified the list condition (G) has full measure and implies the estimates for every test and every real endpoint. The separate time-limited universal machine of (R) still requires an implementation proof.
- Proved the physical row identity and shortest-vector characterization. Compared the lattice products on dyadic blocks, handled both signs in the original integral, then transferred the bounds to every sufficiently large real scale and all admissible real window lengths. The resulting companion estimate under (G) and the almost-everywhere theorem are independent of the pending Schwartz-weighted count.
- Ran direct Lean and Lake in separate fresh directories with the same pinned cache. Added the final rational condition module to each build and checked the complete dependency reports. Lake completed 3349 jobs. Direct Lean reported 359 of 359 theorem names, using at most propext, Classical.choice and Quot.sound. Both builds were warning-free. The finite Python diagnostics passed. The small evaluation file below runs with lake env lean Exercise.lean after lake build.

```lean
import ArithmeticRanks
open BoxCount
#eval (List.range 6).map (thresholdInt 2)
#eval (markList (n:=2) 1 (fun _ p => (p 0+p 2:ℤ)) 1).map List.ofFn
#eval (modesQ 2 2, radiusQ 2 2, maxDepth 2 2)
#eval (heightQ 2 0 0, normQ (1/32) (3,4))
#eval normQ (1/128) (phaseQ 32 (1/4))
#eval rankDecoder 2 0 0 ⟨0,⟨0,by decide⟩⟩ |>.isSome
```

The last call tests the empty box. Neither these examples nor the finite diagnostics enumerate a physically large grid. The uniform error and escape results are theorems. No public posting was made.

## 2026-12-28, 02:06–02:48 UTC

Continued PC-2091 under (G) after reviewing the expert package and existing arguments. Used local pinned dependencies. Developed the discrete transform, sharp cutoff bounds, Schwartz transfer, Fourier inversion and the two-sided integration estimates. Replaced multidimensional Poisson summation by a unit-cell quadrature argument, then used it for the central lattice sum and every sign graph. Proved the truncated formula for real M and L. Proved decay of the continuous integral by a shift reversing the phase of the correlation. The counting appendix records the remaining density problem.

The direct Lean log was extended in three stages. Checked 553 of 553 theorem reports across 173 modules. The dependency sets are contained in propext, Classical.choice and Quot.sound. A second build used a new Lake directory for 165 modules and added the eight correlation modules, finishing 3412 jobs without warnings. Both finite Python runs passed. The official status and public indexes showed no matching submission or result at the check. The repository remains private pending a complete proof and review.

## 2026-12-28, 03:36–04:06 UTC

- Rechecked the expert package and compared the two task texts. Continued the argument under (G). The final manuscript states only this hypothesis. The earlier time-bounded machine condition (R) is a different experiment and is not needed for the result.
- Used the first absolute moment of the oscillatory integral to remove the cutoff. Verified rescaling by the distinguished coefficient and the little-o estimate at mean spacing. For the cone integral we needed a bound through the degenerate fiber. Choosing the larger of two difference coordinates as pivot gives a strip whose width cancels the reciprocal pivot. Used two disjoint charts and verified the Euclidean Gram matrices in coordinates. Also formalized the dimension bound on bad ratios and compared the height with the actual product of three matrices. An attempted simplification of a scaled function at unit scale made no progress for graph integrability. Applying integrability of the Schwartz restriction directly resolved it.
- At 03:59 UTC compiled the final theorem. Two independent builds started in fresh project directories using only the local pinned dependency cache. Ran lake build and direct lean -j4 -o NAME.olean NAME.lean in import order. Lake finished 3464 jobs. Each log contained 675 of 675 theorem reports across 214 modules, with no warnings. Dependencies are contained in propext, Classical.choice and Quot.sound. Ran python3 -I audit.py, checked all nine dependency revisions and compared sources with both build copies. The expanded definitions printed by Inspect.lean agreed in both runs. Ran the Lean examples recorded above and python3 -I submission/check.py. All finite diagnostics passed.
- The official 03:53:50 UTC snapshot marked PC-2091 free and open. The accepted results, record index, research graph and contribution data had no match. Searches by identifier and title in the official issue tracker found only an unrelated issue numbered 2091 concerning PC-716. Kept this candidate private pending authorization. No official verdict is implied.
