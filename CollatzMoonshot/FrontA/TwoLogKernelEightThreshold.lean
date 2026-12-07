/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelEightSharpMeasure

/-!
# Exponent 7.50 above an explicit height

The sharpened constants give `log(1/cE8srhin) ≤ 10820`, hence the unit
constant at exponent 7.50 for heights at least `10^188000`. The
finite-height lattice range (`TwoLogEightLattice`) completes `EveryIndexEightTarget`.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

attribute [local irreducible] e8RemSharp e8CenSharp e8LcmC e8CR e8CB cE8s cE8sfull cE8srhin

theorem log_e8RemSharp_le : Real.log e8RemSharp ≤ 495 * Real.log 2 := by
  have h := Real.log_le_log e8RemSharp_pos e8RemSharp_le
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem log_e8CenSharp_le : Real.log e8CenSharp ≤ 2873 * Real.log 2 := by
  have h := Real.log_le_log e8CenSharp_pos e8CenSharp_le
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem log_e8LcmC_eq : Real.log e8LcmC = 80 + 648 * 1.0016 := by
  unfold e8LcmC
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_exp]
  norm_num

theorem log_144_eq : Real.log 144 = 4 * Real.log 2 + 2 * Real.log 3 := by
  rw [show (144 : ℝ) = 2 ^ (4 : ℕ) * 3 ^ (2 : ℕ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  norm_num

theorem log_e8CR_le : Real.log e8CR ≤
    80 + 648 * 1.0016 + 499 * Real.log 2 + 2 * Real.log 3 := by
  have hL : (0 : ℝ) < e8LcmC := lt_of_lt_of_le zero_lt_one e8LcmC_one
  have hR : (0 : ℝ) < 144 * e8RemSharp := mul_pos (by norm_num) e8RemSharp_pos
  unfold e8CR
  rw [Real.log_mul hL.ne' hR.ne',
    Real.log_mul (by norm_num) e8RemSharp_pos.ne', log_e8LcmC_eq, log_144_eq]
  linarith only [log_e8RemSharp_le]

theorem log_e8CB_le : Real.log e8CB ≤
    80 + 648 * 1.0016 + 2877 * Real.log 2 + 2 * Real.log 3 := by
  have hL : (0 : ℝ) < e8LcmC := lt_of_lt_of_le zero_lt_one e8LcmC_one
  have hB : (0 : ℝ) < 144 * e8CenSharp := mul_pos (by norm_num) e8CenSharp_pos
  unfold e8CB
  rw [Real.log_mul hL.ne' hB.ne',
    Real.log_mul (by norm_num) e8CenSharp_pos.ne', log_e8LcmC_eq, log_144_eq]
  linarith only [log_e8CenSharp_le]

/-- The fixed constant is bounded by a finite, certified logarithmic budget. -/
theorem log_inv_cE8srhin_le : Real.log (1 / cE8srhin) ≤ 10820 := by
  have hCR : 0 < e8CR := lt_of_lt_of_le zero_lt_one e8CR_one
  have hCB := e8CB_pos
  have he : 1 / cE8srhin =
      2 * e8CB * (Real.exp 1.0016 * (461/25)) ^ 2 *
        (6 * e8CR) ^ (7.475 : ℝ) * (3 : ℝ) ^ (7.475 : ℝ) *
        (3 : ℝ) ^ (7.475 : ℝ) := by
    unfold cE8srhin cE8sfull cE8s
    field_simp <;> ring
  rw [he]
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Real.log_exp]
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [h6]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_e8CR_le, log_e8CB_le, log_461_25_le,
    FirstCrossing.log_two_bounds.2, FirstCrossing.log_three_bounds.2]

/-- The small exponent margin `7.50 - 7.475 = 1/40` absorbs the constant. -/
theorem cE8srhin_threshold :
    (1 / cE8srhin) ^ (1 / ((7.5 : ℝ) - 7.475)) ≤ 10 ^ 188000 := by
  have hpos : 0 < 1 / cE8srhin := one_div_pos.mpr cE8srhin_pos
  have hl := log_inv_cE8srhin_le
  have hl2 := FirstCrossing.log_two_bounds.1
  have hl5 := log_five_gt
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.rpow_def_of_pos hpos,
    show (10 : ℝ) ^ 188000 = Real.exp (188000 * Real.log 10) by
      rw [show (188000 : ℝ) * Real.log 10 = Real.log ((10 : ℝ) ^ 188000) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]]
  apply Real.exp_le_exp.mpr
  rw [h10, show (1 : ℝ) / ((7.5 : ℝ) - 7.475) = 40 by norm_num]
  linarith only [hl, hl2, hl5]

/-- Unit constant, exponent 7.50, in Rhin's height above the certified threshold. -/
theorem log23_large_eight_rhin (hP : PsiRateE14) (a b d : ℤ)
    (hH : (10 : ℝ) ^ 188000 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(7.5 : ℝ)) ≤
      |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have hH1 : 1 ≤ max |(b : ℝ)| |(d : ℝ)| :=
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans hH
  exact rpow_neg_le_of_measure cE8srhin_pos (by norm_num) hH1
    (log23_explicit_eight_sharp_rhin hP a b d hH1) (cE8srhin_threshold.trans hH)

/-- The same analytic threshold works in the full height. -/
theorem log23_large_eight (hP : PsiRateE14) (a b d : ℤ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hH : (10 : ℝ) ^ 188000 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(7.5 : ℝ)) ≤
      |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have hc : cE8srhin ≤ cE8sfull := by
    unfold cE8srhin
    exact div_le_self cE8sfull_pos.le (Real.one_le_rpow (by norm_num) (by norm_num))
  have hm := (div_le_div_of_nonneg_right hc (Real.rpow_nonneg
    (zero_le_one.trans (one_le_height hne)) _)).trans
      (log23_explicit_eight_sharp hP a b d hne)
  exact rpow_neg_le_of_measure cE8srhin_pos (by norm_num) (one_le_height hne)
    hm (cE8srhin_threshold.trans hH)

/-- Source-facing large-height result with the two literature inputs. -/
theorem log23_large_eight_rhin_of_buthe_bklnw
    (hB : ButhePsi19) (hK : BKLNWPsiTable8Tail) (a b d : ℤ)
    (hH : (10 : ℝ) ^ 188000 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(7.5 : ℝ)) ≤
      |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  log23_large_eight_rhin (psiRateE14_of_buthe_bklnw hB hK) a b d hH

/-- The finite-height obligation at the exact rational exponent `15/2`.
Proved by a de Weger lattice chain plus the small-height check
(`eightFiniteRange`, `TwoLogEightSevenFive`); not a literature assumption. -/
def EightFiniteRange : Prop :=
  ∀ a b d : ℤ, 2 ≤ max |(b : ℝ)| |(d : ℝ)| →
    max |(b : ℝ)| |(d : ℝ)| ≤ (10 : ℝ) ^ 188000 →
      (max |(b : ℝ)| |(d : ℝ)|) ^ (-(7.5 : ℝ)) ≤
        |(a : ℝ) + b * Real.log 2 + d * Real.log 3|

/-- The every-height target reduces to the finite lattice range. -/
theorem everyIndexEightTarget_of_finite_range (hfinite : EightFiniteRange) :
    EveryIndexEightTarget := by
  intro hP a b d h2
  rcases le_total ((10 : ℝ) ^ 188000) (max |(b : ℝ)| |(d : ℝ)|) with h | h
  · exact log23_large_eight_rhin hP a b d h
  · exact hfinite a b d h2 h

end CollatzMoonshot.FrontA.TwoLog
