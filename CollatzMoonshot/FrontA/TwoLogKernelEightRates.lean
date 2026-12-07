/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelEight

/-!
# The certified eighth-factor rates leave room below 7.50

This module checks the logarithmic inequality for remainder rate `87/400`,
coefficient rate `461/25`, and the psi rate `1.0016`. It does not
assert a Diophantine measure: the simultaneous-form assembly is still needed.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real

theorem log_461_25_le :
    Real.log (461/25) ≤ Real.log 2 + 2 * Real.log 3 + 11/450 := by
  have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have he : Real.log (461/25) = Real.log 18 + Real.log (461/450) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 461/450)
  rw [he, h18]
  linarith

theorem log_400_87_ge :
    3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 + 339015/10000000 ≤
      Real.log (400/87) := by
  have h409 : Real.log (40/9) = 3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (40 : ℝ) = 2 ^ (3 : ℕ) * 5 by norm_num,
      show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have he : Real.log (400/87) = Real.log (40/9) - Real.log (29/30) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hs := Real.abs_log_sub_add_sum_range_le (x := (1 : ℝ)/30) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  rw [abs_le] at hs
  rw [he, h409]
  linarith [hs.1, hs.2]

/-- The actual rational envelope rates satisfy exponent `7.475` at psi rate
`1.0016`. This is the exponent inequality, not yet a measure theorem. -/
theorem eightKernel_exponent_ok :
    Real.log (Real.exp 1.0016 * (461/25)) ≤
      (7.475 : ℝ) * Real.log (1 / (Real.exp 1.0016 * (87/400))) := by
  have hb := log_461_25_le
  have ha := log_400_87_ge
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hl5 := log_five_gt
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp,
    one_div, Real.log_inv, Real.log_mul (Real.exp_pos _).ne' (by norm_num),
    Real.log_exp, show (87/400 : ℝ) = (400/87)⁻¹ by norm_num, Real.log_inv]
  linarith [hl2.1, hl2.2, hl3.1, hl3.2]

theorem eightKernel_rates_ok :
    Real.exp 1.0016 * (87/400) < 1 ∧ 1 ≤ Real.exp 1.0016 * (461/25) := by
  have ha := log_400_87_ge
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hl5 := log_five_gt
  constructor
  · rw [← Real.log_neg_iff (by positivity : 0 < Real.exp 1.0016 * (87/400)),
      Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp,
      show (87/400 : ℝ) = (400/87)⁻¹ by norm_num, Real.log_inv]
    linarith [hl2.1, hl2.2, hl3.1, hl3.2]
  · have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1.0016)
    linarith

end CollatzMoonshot.FrontA.TwoLog
