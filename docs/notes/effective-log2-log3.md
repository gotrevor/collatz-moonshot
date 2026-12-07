# An explicit linear-independence measure for 1, log 2, log 3 at every height

[ Claude wrote this note at my direction.  The Lean files it links are the authority.  -Trevor ]

**Abstract.**  For all integers `a, b, d`, not all zero, with `H = max(|a|, |b|, |d|) ≥ 2`, we prove

```text
|a + b·log 2 + d·log 3|  ≥  H^(−17/2),
```

with constant `1` and no hypothesis, and the same bound in Rhin's height `H' = max(|b|, |d|) ≥ 2`.
Assuming two published explicit bounds for Chebyshev's `ψ` (Büthe 2018; Broadbent, Kadiri, Lumley,
Ng and Wilk 2021), entered as named hypotheses, the exponent improves to `15/2`.  The proof is the
Rhin–Wu integral method with a seven-factor kernel above `H = 10^45200`, and a chain of de Weger
lattice reductions plus a brute force below it.  Everything is checked in Lean 4 with Mathlib.
To our knowledge the best previously published exponent valid at *every* height is Rhin's `13.3`
(1987).

All declarations are linked at commit [`1668c97`][commit].

## Statements

[`AllHeightLog23Measure μ`][def-all] says: for all `a, b, d ∈ ℤ`, not all zero, with
`H = max(|a|, |b|, |d|) ≥ 2`,

```text
H^(−μ) ≤ |a + b·log 2 + d·log 3|.
```

[`RhinHeightLog23Measure μ`][def-rhin] is the same with `H` replaced by `H' = max(|b|, |d|)`, the
height of the coefficients of the logarithms only, which is the convention of Rhin 1987.

**Theorem 1** ([`allHeight_measure_eightHalf`][t1], [`rhinHeight_measure_eightHalf`][t1r]).
`AllHeightLog23Measure (17/2)` and `RhinHeightLog23Measure (17/2)`, unconditionally.

**Theorem 2** ([`allHeight_measure_seven_five_of_buthe_bklnw`][t2],
[`rhinHeight_measure_seven_five_of_buthe_bklnw`][t2r]).  If `ButhePsi19` and
`BKLNWPsiTable8Tail` hold (below), then `AllHeightLog23Measure (15/2)` and
`RhinHeightLog23Measure (15/2)`.

**Why `H ≥ 2`.**  With constant `1` the inequality fails at `H = 1`: `(a, b, d) = (1, −1, 0)` gives
`|1 − log 2| ≈ 0.307 < 1 = 1^(−μ)` for every `μ`.  The brute-force part of the proof checks the
small heights `2 ≤ H < 10` directly.

**The two height conventions.**  Since `H' ≤ H`, a bound `H'^(−μ)` is the stronger inequality
wherever both apply.  But the full-height statement also covers forms with `H' ≤ 1 < H`, such as
`a ± log 2` with `|a| ≥ 2`, which Rhin's convention excludes.  Neither follows from the other at the
same exponent with constant `1`, so both are proved.

## The literature hypotheses of Theorem 2

Both are stated in [`TwoLogDusart.lean`][dusart] and passed as arguments; they are not axioms.

* [`ButhePsi19`][buthe]: `|x − ψ(x)| ≤ 0.94·√x` for `11 < x ≤ 10^19`.  J. Büthe, *An analytic
  method for bounding ψ(x)*, Math. Comp. **87** (2018) 1991–2009, Theorem 2, equation (1.5)
  (arXiv:1511.02032v2, p. 2).  Transcribed literally, including the strict lower and inclusive
  upper endpoint.
* [`BKLNWPsiTable8Tail`][bklnw]: `ψ(x) − x ≤ 1.93378·10⁻⁸·x` for `x ≥ 10^19`.  S. Broadbent,
  H. Kadiri, A. Lumley, N. Ng, K. Wilk, *Sharper bounds for the Chebyshev function θ(x)*,
  arXiv:2002.11068v2, Theorem 2, (1.3), specialised to `b = 19 log 10`, with
  `ε(19 log 10) = 1.93378·10⁻⁸` from Table 8 (stated just below Corollary 15.1, p. 25).  This is
  the one-sided upper bound exactly as in the source.

Together they give `ψ(x) ≤ 1.0016·x` for `x ≥ e^14` ([`psiRateE14_of_buthe_bklnw`][bridge]): Büthe
covers `[e^14, 10^19]` because `0.94·√x ≤ 0.0016·x` there, and BKLNW covers the rest.  The step most
worth an expert's eye is the BKLNW specialisation: that Theorem 2 with the Table 8 value
`ε(19 log 10)` gives an upper bound valid for *all* `x ≥ 10^19`, not only on the finite rows of
Table 8.

## Proof outline

The proof splits at a height `T`: an analytic bound for `H ≥ T` and a computation for
`2 ≤ H ≤ T` ([`allHeight_of_split`][split]).  For Theorem 1, `T = 10^45200`.

**1. Denominators: `lcm(1, …, N) ≤ e^(1.043 N)` for every `N`** ([`lcmRate_1043`][lcm]).  This is
an unconditional Chebyshev-type bound, proved by a *staircase certificate*
([`ChebyshevStair.lean`][stair]): a weight vector on the 32 divisors of `2310` whose deficit is
dominated by a difference of two monotone step functions, so that Legendre's formula yields
`D·ψ(x) ≤ T(x) + Σ mⱼ ψ(x/Yⱼ) − Σ eⱼ ψ(x/Zⱼ)`.  Each recursive term is bounded once, from above or
from below, and an upper rate `1.043` and a lower rate are proved together by one strong
induction.  The finite checks over one period, and a base range `N ≤ 2·10⁶`, are certificates
([`ChebyshevStair2310b.lean`][s2310b]).  For comparison, Chebyshev's 1852 weights give `1.10555`.

**2. The kernel, for `H ≥ 10^45200`.**  Following Rhin and Wu, integrals
`∫ P_t(x)/x^(N+1) dx` over `[2, 3]` and `[3, 4]` of an integer polynomial
`P_t = ∏ Qᵢ^(2kᵢt)`, at index `N = 2000t`, give small integer linear forms in
`1, log(3/2), log(4/3)` after clearing denominators by `lcm(1, …, N)`.  The seven factors are Rhin's six, `x − 2`, `x − 3`, `x − 4`,
`5x − 12`, `17x² − 102x + 144`, `19x² − 108x + 144`, plus `6x² − 35x + 48`, with integer weights
`kᵢ = (511, 693, 454, 148, 33, 29, 35)` in that order ([`TwoLogKernelSeven.lean`][k7]).  The generic
transference ([`kernel_measure`][km]) needs five facts about the kernel: degree, content, the decay
rate of the two integrals, the growth rate of the central coefficient, and non-degeneracy of three
consecutive forms.  The rates are proved by sup-norm certificates on partitions of `[2, 4]`, and
non-degeneracy by log-convexity of the integrals.  At `lcm` rate `1.043` the exponent is `8.27`, with
an explicit constant, `log(1/c) ≤ 23840` in Rhin's height.  That gives `H^(−17/2)` for
`H ≥ 10^45200` ([`TwoLogEightHalfAnalytic.lean`][analytic]).  The change of basis to
`1, log 2, log 3` costs a factor of at most `3` in height ([`TwoLogHeadline.lean`][headline]).

**3. The finite range `2 ≤ H ≤ 10^45200`** ([`TwoLogEightHalfLattice.lean`][lattice]).  Nine de
Weger reduction steps at the rational exponent `17/2`,

```text
10^45200 → 10^10636 → 10^2503 → 10^590 → 10^140 → 10^34 → 10^9 → 10^3 → 10^2 → 10,
```

each showing that no form with `|b|, |d| ≤ X` is smaller than `X^(−17/2)` unless its height is
below the next threshold ([`LatG.step_cover_q`][stepq]).  A brute force over `H < 10` finishes at
exponent `8`.  The logarithms are certified to `10^(−135640)` by fixed-point series.  The reduced
bases were found by an integral LLL written in Lean ([`TwoLogLLL.lean`][lll]) and run offline;
correctness never depends on the reduction, because the check recomputes the rounded logs and
verifies `U·Vᵀ = I`, the `LDLᵀ` pivots and the final inequality in exact arithmetic.

**Theorem 2** follows the same plan with an eighth factor, `13x² − 72x + 96`, in a family defined at
every even index ([`TwoLogKernelEight.lean`][k8]).  The denominator bound is
`log lcm(1, …, N) ≤ 1.0016·N + 80`: the hypotheses above give it for `N ≥ e^14`, and a running check
below `e^14` gives the rest ([`ChebyshevDusart.lean`][chebdusart]).  The analytic part covers
`H ≥ 10^188000` ([`TwoLogKernelEightThreshold.lean`][thr]), and ten lattice steps at exponent
`15/2` cover the range below it ([`TwoLogEightLattice.lean`][lat8]).

## Trust base and reproduction

`#print axioms` on each headline lists `propext`, `Classical.choice`, `Quot.sound`, and the
`native_decide` certificates of the computational steps: 36 for Theorem 1, 18 for Theorem 2 (whose
two literature inputs are hypotheses, not axioms).  `native_decide` trusts the Lean compiler as
well as the kernel.  The certificates are the finite checks named above: the `lcm` base ranges, the
staircase period checks, the kernel envelope and central-coefficient certificates, the log brackets
and the lattice steps, and the small-height brute force.  There is no `sorry` and no other axiom.

```sh
lake exe cache get
lake build
lake env lean scripts/AxiomAudit.lean   # the last three lines are the headlines above
```

To build only this result, `lake build CollatzMoonshot.FrontA.TwoLogEightHalf
CollatzMoonshot.FrontA.TwoLogEightSevenFive`.  The lattice modules dominate the build time.

## Prior work, and what is not claimed

Rhin (Progress in Math. **71** (1987), p. 160) proves `|u₀ + u₁ log 2 + u₂ log 3| ≥ H'^(−13.3)` for
every `H' = max(|u₁|, |u₂|) ≥ 2` (Proposition (7)), and `H'^(−7.616)` for `H' ≥ H₀`, where `H₀` is
effectively computable but not given (Proposition (8)).  Wu (Math. Comp. **72** (2003) 901–911)
recomputes the latter as `7.6155`, also only for large heights.  Smaller exponents are known
asymptotically: Bondareva, Luchin and Salikhov (Chebyshevskii Sb. **19**:1 (2018) 15–25,
Theorem 1) give `4.116201` for the same three-term form, for `H ≥ H₀` with `H₀` not explicit (we
have not seen the full text).  Leppälä (Math. Comp. **85** (2016) 2995–3008) gives fully explicit
measures, but for other pairs of logarithms.

So, to our knowledge, Theorem 1 lowers the best published exponent that holds at every height,
in Rhin's height convention, from `13.3` to `8.5`.  It does not improve the asymptotic exponent: `8.5` and `7.5` are well above
`4.116`.  Our literature search covered the sources named here; it was not exhaustive.

[commit]: https://github.com/gotrevor/collatz-moonshot/tree/1668c97208930a928d84158fe14380ef3d195f5f
[def-all]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogAllHeight.lean#L25
[def-rhin]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogTwentyMeasure.lean#L188
[t1]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogEightHalf.lean#L43
[t1r]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogEightHalf.lean#L48
[t2]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogEightSevenFive.lean#L41
[t2r]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogEightSevenFive.lean#L46
[buthe]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogDusart.lean#L61
[bklnw]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogDusart.lean#L78
[bridge]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogDusart.lean#L102
[split]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogTenAnalytic.lean#L170
[lcm]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogEightHalf.lean#L26
[km]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogKernel.lean#L74
[stepq]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogLatticeQ.lean#L40
[dusart]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogDusart.lean
[stair]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/ChebyshevStair.lean
[s2310b]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/ChebyshevStair2310b.lean
[k7]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogKernelSeven.lean
[analytic]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogEightHalfAnalytic.lean
[headline]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogHeadline.lean
[lattice]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogEightHalfLattice.lean
[lll]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogLLL.lean
[k8]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogKernelEight.lean
[chebdusart]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/ChebyshevDusart.lean
[thr]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogKernelEightThreshold.lean
[lat8]: https://github.com/gotrevor/collatz-moonshot/blob/1668c97208930a928d84158fe14380ef3d195f5f/CollatzMoonshot/FrontA/TwoLogEightLattice.lean
