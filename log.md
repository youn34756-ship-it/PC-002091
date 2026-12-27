# Research log · PC-2091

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
