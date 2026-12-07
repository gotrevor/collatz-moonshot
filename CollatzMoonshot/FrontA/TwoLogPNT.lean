/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogEffective
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Rhin-lite measure at the prime-number-theorem rate, exponent `7.92`

`TwoLogEffective.lean` turns any explicit bound `lcmUpto N ≤ C₁·γ^N` into an all-`H` measure for
`{1, log(3/2), log(4/3)}` with exponent `log(18γ)/log(40/(9γ))`.  Rosser–Schoenfeld's
`ψ(x) ≤ 1.03883x` gives `8.68`.  The prime number theorem with an explicit error term lets
`log γ` come down to `1 + ε` for any `ε > 0`, at the price of an (enormous but explicit) constant
`C₁` covering the range below the threshold where the error term becomes small.

The input used here is **Trudgian 2016, Theorem 1** (a named hypothesis `Prop`, `TrudgianPsi`):
`|ψ(x) − x| ≤ x·ε₀(x)` for `x ≥ 23`, `ε₀(x) = √(8/(17π))·X^(1/2)·e^(−X)`, `X = √(log x / 6.455)`.
At `log x ≥ 414` (so `X ≥ 8`) this is `ε₀ ≤ 3.7·10⁻⁴` (`trudgianEps_le`), whence
`lcmUpto N ≤ C₁·e^(1.00037 N)` for all `N` (`lcmUpto_le_of_trudgian`; below the threshold the
elementary Chebyshev bound of `ChebyshevElementary.lean` is used), and the exponent
`(log 18 + 1.00037)/(log(40/9) − 1.00037) = 7.9195…` (`rhinLite_measure_trudgian`).

Headline: `effectiveTwoLogMeasure_of_trudgian : TrudgianPsi → EffectiveTwoLogMeasure 7.92`.

The limit of this route (`ε → 0`) is `log(18e)/log(40/(9e)) = 7.9128`: the coarse Rhin-lite rates
`9/40`, `18`, not the denominator, now set the exponent.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real

/-- Trudgian's error function `ε₀(x) = √(8/(17π))·X^(1/2)·e^(−X)`, `X = √(log x / 6.455)`. -/
noncomputable def trudgianEps (x : ℝ) : ℝ :=
  √(8 / (17 * π)) * √(√(Real.log x / 6.455)) * Real.exp (-√(Real.log x / 6.455))

/-- **Literature hypothesis (Trudgian 2016, Theorem 1, the `ψ` half).**
T. Trudgian, *Updating the error term in the prime number theorem*, Ramanujan J. 39 (2016)
225–234, Theorem 1: for `x ≥ 23`, `|ψ(x) − x| ≤ x·ε₀(x)` with `ε₀` as in `trudgianEps`
(`R = 6.455`).  Transcribed from PrimeNumberTheoremAnd's statement
`Trudgian.theorem_1_psi` (`IEANTN/SecondarySummary.lean`, there a `sorry`), whose
`Eψ.numericalBound x ε₀` unfolds to `|ψ x − x| / x ≤ ε₀ x`; equivalent for `x > 0`.
The constants were checked against PNT+'s copy, not against the paper.
Only the consequence at `log x ≥ 414` (`ψ(x) ≤ 1.00037·x`) is used; that consequence is much
weaker than what later explicit-PNT papers (Platt–Trudgian 2021, Fiori–Kadiri–Swidinsky 2023)
give, so a slip in the transcribed constants would not change the exponent below. -/
def TrudgianPsi : Prop :=
  ∀ x : ℝ, 23 ≤ x → |Chebyshev.psi x - x| ≤ x * trudgianEps x

/-- `√X·e^(−X)` is at most `√8·e^(−8)` for `X ≥ 8`. -/
theorem sqrt_mul_exp_neg_le {X : ℝ} (hX : 8 ≤ X) :
    √X * Real.exp (-X) ≤ √8 * Real.exp (-8) := by
  have h8 : (0 : ℝ) < 8 := by norm_num
  -- `√(X/8) ≤ X/8 ≤ 1 + (X − 8) ≤ e^(X−8)`
  have hq : 1 ≤ X / 8 := by rw [le_div_iff₀ h8]; linarith
  have hs : √(X / 8) ≤ X / 8 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have he : X / 8 ≤ Real.exp (X - 8) := by
    have := Real.add_one_le_exp (X - 8); linarith
  have hsq : √X = √8 * √(X / 8) := by
    rw [← Real.sqrt_mul h8.le]; congr 1; field_simp
  have hexp : Real.exp (-8) = Real.exp (X - 8) * Real.exp (-X) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsq, hexp, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (hs.trans he) (Real.exp_pos _).le

/-- `√(64/(17π)) ≤ 1.095`. -/
theorem sqrt_trudgian_const_le : √(8 / (17 * π)) * √8 ≤ 1.095 := by
  rw [← Real.sqrt_mul (by positivity)]
  rw [Real.sqrt_le_left (by norm_num)]
  have hπ := Real.pi_gt_d6
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- `e^(−8) ≤ 1/2980`. -/
theorem exp_neg_eight_le : Real.exp (-8) ≤ 1 / 2980 := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have he := Real.exp_one_gt_d9
  have : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (2980 : ℝ) ≤ 2.7182818283 ^ 8 := by norm_num
    _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he.le 8

/-- **`ε₀(x) ≤ 3.7·10⁻⁴` once `log x ≥ 414`** (then `X = √(log x/6.455) ≥ 8`). -/
theorem trudgianEps_le {x : ℝ} (hx : 414 ≤ Real.log x) : trudgianEps x ≤ 0.00037 := by
  set X := √(Real.log x / 6.455) with hXdef
  have hX : 8 ≤ X := by
    rw [hXdef, Real.le_sqrt (by norm_num) (by positivity)]
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h1 := sqrt_mul_exp_neg_le hX
  have hc := sqrt_trudgian_const_le
  have he := exp_neg_eight_le
  unfold trudgianEps
  rw [← hXdef, mul_assoc]
  calc √(8 / (17 * π)) * (√X * Real.exp (-X))
      ≤ √(8 / (17 * π)) * (√8 * Real.exp (-8)) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = (√(8 / (17 * π)) * √8) * Real.exp (-8) := by ring
    _ ≤ 1.095 * (1 / 2980) :=
        mul_le_mul hc he (Real.exp_pos _).le (by norm_num)
    _ ≤ 0.00037 := by norm_num

/-- **Explicit `ψ(x) ≤ 1.00037·x` for `x ≥ e^414`, from Trudgian.** -/
theorem psi_le_of_trudgian (hT : TrudgianPsi) {x : ℝ} (hx : Real.exp 414 ≤ x) :
    Chebyshev.psi x ≤ 1.00037 * x := by
  have h23 : (23 : ℝ) ≤ Real.exp 414 := by
    have := Real.add_one_le_exp (414 : ℝ); linarith
  have hxpos : 0 < x := by linarith
  have hlog : 414 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hx
  have hT' := hT x (by linarith)
  have hε := trudgianEps_le hlog
  have h1 : Chebyshev.psi x - x ≤ x * trudgianEps x := le_trans (le_abs_self _) hT'
  have h2 : x * trudgianEps x ≤ x * 0.00037 := mul_le_mul_of_nonneg_left hε hxpos.le
  linarith

/-- The constant covering the range `N < e^414` (elementary Chebyshev there). -/
noncomputable def trudgianC₁ : ℝ := Real.exp (330034 + Real.exp 414 / 5)

/-- **`lcmUpto N ≤ C₁·e^(1.00037 N)` for every `N`, from Trudgian.**  Above `e^414`: Trudgian.
Below: `lcmUpto N ≤ e^330034·e^((33.2/30)N)` (`ChebyshevElem.lcmUpto_le_elementary`) and
`(33.2/30 − 1.00037)·N ≤ e^414/5`. -/
theorem lcmUpto_le_of_trudgian (hT : TrudgianPsi) (N : ℕ) :
    (Nat.lcmUpto N : ℝ) ≤ trudgianC₁ * Real.exp 1.00037 ^ N := by
  have hpos : (0 : ℝ) < Nat.lcmUpto N := by exact_mod_cast Nat.lcmUpto_pos N
  have hC : 1 ≤ trudgianC₁ := Real.one_le_exp (by positivity)
  rcases le_or_gt (Real.exp 414) (N : ℝ) with hN | hN
  · have h := psi_le_of_trudgian hT hN
    rw [Chebyshev.psi_eq_log_lcmUpto] at h
    calc (Nat.lcmUpto N : ℝ) = Real.exp (Real.log (Nat.lcmUpto N)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (1.00037 * N) := Real.exp_le_exp.mpr h
      _ = 1 * Real.exp 1.00037 ^ N := by rw [one_mul, ← Real.exp_nat_mul]; ring_nf
      _ ≤ trudgianC₁ * Real.exp 1.00037 ^ N :=
          mul_le_mul_of_nonneg_right hC (pow_nonneg (Real.exp_pos _).le _)
  · have h := ChebyshevElem.lcmUpto_le_elementary N
    calc (Nat.lcmUpto N : ℝ) ≤ Real.exp 330034 * Real.exp (33.2 / 30) ^ N := h
      _ = Real.exp (330034 + (33.2 / 30) * N) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (330034 + Real.exp 414 / 5 + 1.00037 * N) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          nlinarith
      _ = trudgianC₁ * Real.exp 1.00037 ^ N := by
          rw [trudgianC₁, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-- **Effective measure, exponent `7.92`, conditional on Trudgian's explicit PNT.**  The
Rhin-lite forms with `lcmUpto N ≤ C₁·e^(1.00037 N)` give, for all nonzero `(p, q, r)`,
`|p + q·log(3/2) + r·log(4/3)| ≥ c / H^7.92` with the explicit constant below.  The sharp
exponent at `log γ = 1.00037` is `7.91950`. -/
theorem rhinLite_measure_trudgian (hT : TrudgianPsi) (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * trudgianC₁ * ((18 * Real.exp 1.00037) ^ 2000) ^ (2 + 1) *
          (6 * trudgianC₁) ^ (7.92 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (7.92 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hl5 := log_five_gt
  have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring
  have h409 : Real.log (40 / 9) = 3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (40 : ℝ) = 2 ^ (3 : ℕ) * 5 by norm_num, show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have hexp : Real.exp 1.00037 < 40 / 9 := by
    rw [← Real.lt_log_iff_exp_lt (by norm_num), h409]; linarith [hl2.1, hl3.2]
  refine rhinLite_measure_of_lcm_bound trudgianC₁ (Real.exp 1.00037) 7.92
    (Real.one_le_exp (by positivity)) ?_ (by linarith)
    (fun t => lcmUpto_le_of_trudgian hT _) ?_ p q r h
  · have := Real.one_le_exp (show (0 : ℝ) ≤ 1.00037 by norm_num); linarith
  · rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, h18]
    have h40 : Real.log 40 = 3 * Real.log 2 + Real.log 5 := by
      rw [show (40 : ℝ) = 2 ^ (3 : ℕ) * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    rw [h40, h9]
    linarith [hl2.1, hl2.2, hl3.1, hl3.2]

/-- **Conditional on Trudgian's explicit PNT: exponent `7.92`** (`rhinLite_measure_trudgian`). -/
theorem effectiveTwoLogMeasure_of_trudgian (hT : TrudgianPsi) :
    EffectiveTwoLogMeasure 7.92 :=
  ⟨_, by unfold trudgianC₁; positivity, rhinLite_measure_trudgian hT⟩

end CollatzMoonshot.FrontA.TwoLog
