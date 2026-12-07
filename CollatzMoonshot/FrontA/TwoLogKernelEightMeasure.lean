/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelEightDet
import CollatzMoonshot.FrontA.TwoLogKernelEightShiftBounds
import CollatzMoonshot.FrontA.TwoLogKernelEightRates
import CollatzMoonshot.FrontA.TwoLogEveryIndex
import CollatzMoonshot.FrontA.ChebyshevDusart

/-!
# An explicit 7.475 measure from the every-index eighth-factor family

The common denominator index is `2t+648`. Its fixed offset enters the
constant, while the step is two. The same-index determinant removes the
three-block nonvanishing window. The result has an explicit positive
constant; the all-height unit-constant 7.50 bound adds the lattice range
(`TwoLogEightSevenFive`).
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- One envelope constant for all three shifted remainders and coefficients. -/
noncomputable def e8CommonC : ℝ := 144 * max e8remainderC e8centralC

theorem e8CommonC_one : 1 ≤ e8CommonC := by
  have : 1 ≤ max e8remainderC e8centralC := e8remainderC_one.trans (le_max_left _ _)
  unfold e8CommonC
  linarith

theorem e8CommonC_rem : 144 * e8remainderC ≤ e8CommonC :=
  mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)

theorem e8CommonC_cen : 144 * e8centralC ≤ e8CommonC :=
  mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

/-- The fixed common-index offset in the lcm bound. -/
noncomputable def e8LcmC : ℝ := Real.exp 80 * Real.exp 1.0016 ^ 648

theorem e8LcmC_one : 1 ≤ e8LcmC := by
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
    (one_le_pow₀ (Real.one_le_exp (by norm_num)))

theorem e8Family_lcm_le (hP : PsiRateE14) (t : ℕ) :
    (Nat.lcmUpto (e8FamilyIndex t) : ℝ) ≤ e8LcmC * Real.exp 1.0016 ^ (2 * t) := by
  have h := ChebyshevCert.lcmUpto_le_of_psiRate hP (e8FamilyIndex t)
  have he : e8FamilyIndex t = 648 + 2 * t := by simp only [e8FamilyIndex]; omega
  simpa only [he, pow_add, e8LcmC, mul_assoc] using h

/-- Envelope constant after lcm clearing. -/
noncomputable def e8C₀ : ℝ := e8LcmC * e8CommonC

theorem e8C₀_one : 1 ≤ e8C₀ := one_le_mul_of_one_le_of_one_le e8LcmC_one e8CommonC_one

attribute [local irreducible] e8C₀

/-- Explicit two-log measure constant, with only one ceiling factor. -/
noncomputable def cE8 : ℝ :=
  1 / (2 * e8C₀ * (Real.exp 1.0016 * (461/25)) ^ 2 * (6 * e8C₀) ^ (7.475 : ℝ))

theorem cE8_pos : 0 < cE8 := by
  have hC : 0 < e8C₀ := lt_of_lt_of_le zero_lt_one e8C₀_one
  unfold cE8
  positivity

theorem cE8_le_one : cE8 ≤ 1 := by
  have hC := e8C₀_one
  have hβ := one_le_pow₀ eightKernel_rates_ok.2 (n := 2)
  have hR : 1 ≤ (6 * e8C₀) ^ (7.475 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hD : 1 ≤ 2 * e8C₀ * (Real.exp 1.0016 * (461/25)) ^ 2 *
      (6 * e8C₀) ^ (7.475 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hβ) hR
  exact (div_le_one (lt_of_lt_of_le zero_lt_one hD)).mpr hD

attribute [local irreducible] cE8

/-- **Every-index eighth-factor measure with exponent 7.475.** The only
analytic hypothesis is the rate `PsiRateE14`. -/
theorem eightKernel_measure (hP : PsiRateE14) (p q r : ℤ)
    (hpqr : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    cE8 / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (7.475 : ℝ) ≤
      |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  classical
  unfold cE8
  choose A₁ A₂ hA₁ hA₂ using e8Family_forms
  have hL0 (t : ℕ) : (0 : ℝ) ≤ Nat.lcmUpto (e8FamilyIndex t) := by positivity
  have hrem (t : ℕ) (I : ℝ)
      (hI : |I| ≤ e8CommonC * (87/400 : ℝ) ^ (2 * t)) :
      |(Nat.lcmUpto (e8FamilyIndex t) : ℝ) * I| ≤
        e8C₀ * ((Real.exp 1.0016 * (87/400)) ^ 2) ^ t := by
    rw [abs_mul, abs_of_nonneg (hL0 t)]
    calc _ ≤ (e8LcmC * Real.exp 1.0016 ^ (2 * t)) *
          (e8CommonC * (87/400 : ℝ) ^ (2 * t)) :=
        mul_le_mul (e8Family_lcm_le hP t) hI (abs_nonneg _)
          (mul_nonneg (zero_le_one.trans e8LcmC_one) (by positivity))
      _ = _ := by rw [← pow_mul, mul_pow]; unfold e8C₀; ring
  obtain ⟨hα, hβ⟩ := eightKernel_rates_ok
  refine measure_of_form_family (Real.log (3 / 2)) (Real.log (4 / 3))
    A₁ A₂ e8FormB e8C₀ ((Real.exp 1.0016 * (87/400)) ^ 2)
    ((Real.exp 1.0016 * (461/25)) ^ 2) 7.475 e8C₀_one (by positivity)
    (pow_lt_one₀ (by positivity) hα (by norm_num)) (one_le_pow₀ hβ) ?_ ?_ ?_ ?_ ?_
    p q r hpqr
  · have hμ := eightKernel_exponent_ok
    rw [← inv_pow, Real.log_pow, Real.log_pow]
    simp only [one_div] at hμ
    norm_num only [Nat.cast_ofNat]
    linarith
  · intro t i
    rw [← hA₁ t i]
    apply hrem
    exact (e8ShiftPoly_rem23 t i (by omega)).trans
      (mul_le_mul_of_nonneg_right e8CommonC_rem (by positivity))
  · intro t i
    rw [← hA₂ t i]
    apply hrem
    exact (e8ShiftPoly_rem34 t i (by omega)).trans
      (mul_le_mul_of_nonneg_right e8CommonC_rem (by positivity))
  · intro t i
    rw [e8FormB_cast, abs_mul, abs_of_nonneg (hL0 t)]
    have hc := (e8ShiftPoly_cen_le t i (by omega)).trans
      (mul_le_mul_of_nonneg_right e8CommonC_cen (by positivity))
    calc _ ≤ (e8LcmC * Real.exp 1.0016 ^ (2 * t)) *
          (e8CommonC * (461/25 : ℝ) ^ (2 * t)) :=
        mul_le_mul (e8Family_lcm_le hP t) hc (abs_nonneg _)
          (mul_nonneg (zero_le_one.trans e8LcmC_one) (by positivity))
      _ = _ := by rw [← pow_mul, mul_pow]; unfold e8C₀; ring
  · intro p q r h t
    exact e8Family_nonvanishing t (A₁ t) (A₂ t) (hA₁ t) (hA₂ t) p q r h

/-- The explicit constant in the full height for `(1, log 2, log 3)`. -/
noncomputable def cE8full : ℝ := cE8 / 3 ^ (7.475 : ℝ)

theorem cE8full_pos : 0 < cE8full := div_pos cE8_pos (by positivity)

theorem cE8full_le_one : cE8full ≤ 1 := by
  have h3 : 1 ≤ (3 : ℝ) ^ (7.475 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  exact (div_le_one (by positivity)).mpr (cE8_le_one.trans h3)

attribute [local irreducible] cE8full

/-- Exponent 7.475 with an explicit positive constant, at every full height. -/
theorem log23_explicit_eight (hP : PsiRateE14) (a b d : ℤ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cE8full / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (7.475 : ℝ) ≤
      |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  simpa only [cE8full] using
    log23_of_twoLog (by norm_num) cE8_pos.le (eightKernel_measure hP) a b d hne

/-- Source-facing version of the explicit eighth-factor measure. -/
theorem log23_explicit_eight_of_buthe_bklnw (hB : ButhePsi19) (hK : BKLNWPsiTable8Tail)
    (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cE8full / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (7.475 : ℝ) ≤
      |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  log23_explicit_eight (psiRateE14_of_buthe_bklnw hB hK) a b d hne

/-- The explicit constant for Rhin's height `max(|b|,|d|)`. -/
noncomputable def cE8rhin : ℝ := cE8full / 3 ^ (7.475 : ℝ)

theorem cE8rhin_pos : 0 < cE8rhin := div_pos cE8full_pos (by positivity)

theorem cE8rhin_le_one : cE8rhin ≤ 1 := by
  have h3 : 1 ≤ (3 : ℝ) ^ (7.475 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  exact (div_le_one (by positivity)).mpr (cE8full_le_one.trans h3)

/-- Exponent 7.475 with an explicit positive constant in Rhin's height. -/
theorem log23_explicit_eight_rhin (hP : PsiRateE14) (a b d : ℤ)
    (hH : 1 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    cE8rhin / (max |(b : ℝ)| |(d : ℝ)|) ^ (7.475 : ℝ) ≤
      |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H' := max |(b : ℝ)| |(d : ℝ)| with hH'
  set Λ := (a : ℝ) + b * Real.log 2 + d * Real.log 3 with hΛ
  by_cases hbig : 1 ≤ |Λ|
  · have hpow : 1 ≤ H' ^ (7.475 : ℝ) := Real.one_le_rpow hH (by norm_num)
    exact ((div_le_one (lt_of_lt_of_le zero_lt_one hpow)).mpr
      (cE8rhin_le_one.trans hpow)).trans hbig
  push_neg at hbig
  have hl2 : Real.log 2 ≤ 7 / 10 := by linarith [FirstCrossing.log_two_bounds.2]
  have hl3 : Real.log 3 ≤ 11 / 10 := by linarith [FirstCrossing.log_three_bounds.2]
  have hl2p : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3p : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hb : |(b : ℝ)| ≤ H' := le_max_left _ _
  have hd : |(d : ℝ)| ≤ H' := le_max_right _ _
  have ha : |(a : ℝ)| ≤ 3 * H' := by
    have e : (a : ℝ) = Λ - (b * Real.log 2 + d * Real.log 3) := by rw [hΛ]; ring
    have t1 : |(a : ℝ)| ≤ |Λ| + |(b : ℝ) * Real.log 2 + d * Real.log 3| := by
      rw [e]; exact abs_sub _ _
    have t2 : |(b : ℝ) * Real.log 2 + d * Real.log 3| ≤
        |(b : ℝ)| * Real.log 2 + |(d : ℝ)| * Real.log 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hl2p, abs_of_nonneg hl3p]
    have t3 := mul_le_mul hb hl2 hl2p (by linarith : 0 ≤ H')
    have t4 := mul_le_mul hd hl3 hl3p (by linarith : 0 ≤ H')
    linarith
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨-, hb0, hd0⟩ := hc
    norm_num [H', hb0, hd0] at hH
  have hHH : max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) ≤ 3 * H' :=
    max_le ha (by change H' ≤ 3 * H'; linarith)
  exact (div_rpow_three_le cE8full_pos.le (by norm_num) (by linarith)
    (lt_of_lt_of_le zero_lt_one (one_le_height hne)) hHH).trans
      (log23_explicit_eight hP a b d hne)

/-- Source-facing Rhin-height version; neither input is the flagged Dusart theorem. -/
theorem log23_explicit_eight_rhin_of_buthe_bklnw
    (hB : ButhePsi19) (hK : BKLNWPsiTable8Tail) (a b d : ℤ)
    (hH : 1 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    cE8rhin / (max |(b : ℝ)| |(d : ℝ)|) ^ (7.475 : ℝ) ≤
      |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  log23_explicit_eight_rhin (psiRateE14_of_buthe_bklnw hB hK) a b d hH

end CollatzMoonshot.FrontA.TwoLog
