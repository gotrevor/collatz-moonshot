/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogAllHeight

/-!
# Every height from one explicit-PNT input

**Why this input rather than Trudgian's.**  `TwoLogPNT` feeds
the kernels with Trudgian 2016, whose error `ε₀(x)` is small only for `log x ≥ 414`.  The
constant covering `N < e^414` is `trudgianC₁ = exp(330034 + e^414/5)` (`TwoLogPNT.lean`), so
`log(1/cTrudgian7) ≈ 10^179` and the threshold of `log23_rhinStyle_trudgian` is
`H₀ ≈ exp(10^181)`: explicit, but no lattice computation can reach it, and no all-height
statement follows.  An input that is already sharp near `10^6` fixes this:

* `ButhePsi19` (Büthe 2018, Theorem 2, (1.5)) and `BKLNWPsiTable8Tail` (BKLNW 2021,
  Theorem 2 and Corollary 15.1, Table 8) give `ψ(x) ≤ 1.0016·x` for `x ≥ e^14`
  (`psiRateE14_of_buthe_bklnw`, proved below).
* Below `e^14 ≈ 1.2·10^6` an exact base check gives `ψ(N) − 1.0016·N ≤ 77.9` (maximum at
  `N = 59753`), so `lcm(1..N) ≤ e^78·e^(1.0016N)` for all `N`.
* The every-index eight-factor kernel (`TwoLogKernelEight`) at this rate gives `H^(−15/2)` for
  `H ≥ 10^188000` (`TwoLogKernelEightThreshold`), and a lattice chain at the rational exponent
  `15/2` (`TwoLogEightLattice`) covers the range below (`TwoLogEightSevenFive`).

The input actually used is the weak consequence `PsiRateE14`. Büthe supplies the
finite range `(11, 10^19]`; BKLNW supplies the unbounded tail. The original Dusart source
is retained only as flagged history: BKLNW p. 20 footnote 3 identifies an incorrect
Ramaré density theorem used in its proof. No current literature-facing headline uses it.

Height convention: Rhin 1987 (8) (`H'^(−7.616)` for `H' ≥ H₀`, `H₀` unstated) uses Rhin's height
`H' = max(|u₁|,|u₂|)`; `DusartAllHeight` here uses the full height.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real

/-- **Historical, flagged hypothesis (Dusart 2018, Theorem 3.3, `k = 4`).**
P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. **45** (2018)
227–251, Theorem 3.3: `|ψ(x) − x| < η_k·x/log^k x` for `x ≥ 2`, `(k, η_k) = (4, 59.18)`.
Transcribed from PrimeNumberTheoremAnd `Dusart.theorem_3_3` (`IEANTN/Dusart.lean`, a `sorry`
there; `Eψ x = |ψ x − x|/x`, `Defs.lean`), with `≤` (weaker).  Not checked against the paper. BKLNW 2021, arXiv:2002.11068v2, p. 20 footnote 3,
flags the Ramaré density theorem used in this proof as incorrect, and Dusart's Theorems
3.2/3.3 and Table 1 as likely affected. Retained as history, not an endorsed literature
input. The current source is `ButhePsi19` together with `BKLNWPsiTable8Tail`. -/
def DusartPsi33k4 : Prop :=
  ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ 59.18 * x / Real.log x ^ 4

/-- **The explicit-PNT input:** `ψ(x) ≤ 1.0016·x` for `x ≥ e^14`.
Derived from `ButhePsi19` and `BKLNWPsiTable8Tail` by `psiRateE14_of_buthe_bklnw`. -/
def PsiRateE14 : Prop := ∀ x : ℝ, Real.exp 14 ≤ x → Chebyshev.psi x ≤ 1.0016 * x

/-- **Literature hypothesis: Büthe 2018, Theorem 2, equation (1.5).**
J. Büthe, *An analytic method for bounding ψ(x)*, Math. Comp. 87 (2018),
1991–2009; https://arxiv.org/pdf/1511.02032v2, p. 2:
“|x − ψ(x)| ≤ 0.94√x for 11 < x ≤ 10¹⁹”.
The strict lower and inclusive upper endpoints are transcribed literally. BKLNW 2021,
Appendix A.3, (A.26) and the proof of Corollary 15.1, independently cite this result. -/
def ButhePsi19 : Prop :=
  ∀ x : ℝ, 11 < x → x ≤ (10 : ℝ) ^ 19 →
    |x - Chebyshev.psi x| ≤ 0.94 * Real.sqrt x

/-- **Literature hypothesis: the global Table-8 tail in BKLNW 2021.**
S. Broadbent, H. Kadiri, A. Lumley, N. Ng, K. Wilk, *Sharper bounds for the
Chebyshev function θ(x)*, https://arxiv.org/pdf/2002.11068v2.
Theorem 2, (1.3), p. 3: “(ψ(x) − x)/x ≤ ε(b), for all x ≥ eᵇ”.
Immediately below Corollary 15.1, p. 25: “Note that by Table 8, we have
ε(19 log 10) = 1.93378 · 10⁻⁸.” We specialize Theorem 2 to
`b = 19 log 10` and multiply by positive `x`. This is a one-sided upper
bound, exactly as in the source; no absolute-value or lower-tail claim is made.
Table 8's individual absolute-error rows apply on finite intervals, with the
last ending at `exp 26000`; the unbounded scope here comes from Theorem 2 with
the Table-8 value, not from extrapolating a finite row. The inputs to these
bounds are Büthe and Platt–Trudgian, not the flagged Dusart/Ramaré proof
(p. 20, footnote 3). -/
def BKLNWPsiTable8Tail : Prop :=
  ∀ x : ℝ, (10 : ℝ) ^ 19 ≤ x →
    Chebyshev.psi x - x ≤ (193378 / 10 ^ 13 : ℝ) * x

/-- Büthe's square-root error is at most `0.0016x` throughout our lower range. -/
theorem buthe_error_le_rate {x : ℝ} (hx : Real.exp 14 ≤ x) :
    0.94 * Real.sqrt x ≤ 0.0016 * x := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he14 : Real.exp 14 = Real.exp 1 ^ 14 := by
    simpa using Real.exp_nat_mul (1 : ℝ) 14
  have hxlarge : (600 : ℝ) ^ 2 ≤ x := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he 14
    rw [← he14] at hp
    norm_num at hp
    linarith
  have hx0 : 0 ≤ x := by linarith
  have hs := Real.sq_sqrt hx0
  have hs0 := Real.sqrt_nonneg x
  have hs600 : 600 ≤ Real.sqrt x := by nlinarith
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs600)]

/-- **Source for `PsiRateE14`.**
Büthe covers `[exp 14, 10^19]`; BKLNW covers `[10^19, ∞)`, including the seam. -/
theorem psiRateE14_of_buthe_bklnw (hB : ButhePsi19) (hK : BKLNWPsiTable8Tail) :
    PsiRateE14 := by
  intro x hx
  have h15 : (15 : ℝ) ≤ Real.exp 14 := by
    have := Real.add_one_le_exp (14 : ℝ); linarith
  have hx0 : 0 ≤ x := by linarith
  rcases le_total x ((10 : ℝ) ^ 19) with hsmall | hlarge
  · have hb := hB x (by linarith) hsmall
    have he := buthe_error_le_rate hx
    have hl := neg_le_abs (x - Chebyshev.psi x)
    linarith
  · have hk := hK x hlarge
    have he : (193378 / 10 ^ 13 : ℝ) * x ≤ 0.0016 * x := by
      exact mul_le_mul_of_nonneg_right (by norm_num) hx0
    linarith

/-- Historical implication only: the flagged Dusart hypothesis would suffice.
The current headlines use `psiRateE14_of_buthe_bklnw`, not this implication. -/
theorem psiRateE14_of_dusart (h : DusartPsi33k4) : PsiRateE14 := by
  intro x hx
  have h15 : (15 : ℝ) ≤ Real.exp 14 := by
    have := Real.add_one_le_exp (14 : ℝ); linarith
  have hxpos : 0 < x := by linarith
  have hlog : 14 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hx
  have h1 := h x (by linarith)
  have h4 : (14 : ℝ) ^ 4 ≤ Real.log x ^ 4 := pow_le_pow_left₀ (by norm_num) hlog 4
  have hL : 0 < Real.log x ^ 4 := by positivity
  have h2 : 59.18 * x / Real.log x ^ 4 ≤ 0.0016 * x := by
    rw [div_le_iff₀ hL]
    have : 59.18 * x ≤ 0.0016 * x * (14 : ℝ) ^ 4 := by nlinarith
    nlinarith
  have h3 := le_abs_self (Chebyshev.psi x - x)
  linarith

/-- An all-height measure with exponent `μ` from the explicit-PNT input
`PsiRateE14` alone. -/
def DusartAllHeight (μ : ℝ) : Prop := PsiRateE14 → AllHeightLog23Measure μ

theorem DusartAllHeight.mono {μ μ' : ℝ} (h : DusartAllHeight μ) (hμ : μ ≤ μ') :
    DusartAllHeight μ' := fun hP => (h hP).mono hμ


/-- **Open question:** exponent `7.3` at every height from the same input.  The
polynomial kernels used here reach about `7.43`; going materially below that appears to need
a different kernel family (for example kernels with poles, in the style of Moor–Rieck). -/
def ConfigNineEightTarget : Prop := DusartAllHeight 7.3

end CollatzMoonshot.FrontA.TwoLog
