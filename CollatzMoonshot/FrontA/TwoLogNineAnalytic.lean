/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogTenAnalytic

/-!
# The seven-factor kernel under Rosser–Schoenfeld, exponent `9` above `10^13110`

`sevenKernel_measure_RS` (exponent `8.21`) with its explicit constant `cRS7`: in Rhin's
height `log(1/c) ≤ 23815` (`log_inv_cRS7r_le`), hence `H^(−9)` for `H ≥ 10^13110`
(`log23_large_nine`, `log23_large_rhin_nine`), conditional on `RosserSchoenfeldPsi`.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

set_option maxRecDepth 20000

/-- The constant in Rhin's height. -/
noncomputable def cRS7r : ℝ := cRS7 / 3 ^ (8.21 : ℝ) / 3 ^ (8.21 : ℝ)

theorem cRS7r_pos : 0 < cRS7r := by unfold cRS7r; have := cRS7_pos; positivity

theorem cRS7r_le : cRS7r ≤ cRS7 / 3 ^ (8.21 : ℝ) := by
  unfold cRS7r
  have h0 : 0 ≤ cRS7 / 3 ^ (8.21 : ℝ) := by have := cRS7_pos; positivity
  exact div_le_self h0 (Real.one_le_rpow (by norm_num) (by norm_num))

/-- `log(1/cRS7r) ≤ 23815` (numerically `24571.1`). -/
theorem log_inv_cRS7r_le : Real.log (1 / cRS7r) ≤ 23815 := by
  have hP : 1 / cRS7r = 2 * (Real.exp 1.03883 * (93 / 5)) ^ 6000
      * (6 : ℝ) ^ (8.21 : ℝ) * (3 : ℝ) ^ (8.21 : ℝ) * (3 : ℝ) ^ (8.21 : ℝ) := by
    unfold cRS7r cRS7
    simp only [mul_one]
    have h6p : (0 : ℝ) < (6 : ℝ) ^ (8.21 : ℝ) := by positivity
    have h3p : (0 : ℝ) < (3 : ℝ) ^ (8.21 : ℝ) := by positivity
    have hGp : (0 : ℝ) < Real.exp 1.03883 * (93 / 5) := by positivity
    generalize Real.exp 1.03883 * (93 / 5) = G at hGp ⊢
    have hG0 : G ≠ 0 := hGp.ne'
    field_simp
    ring
  rw [hP]
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Real.log_exp]
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hb := log_93_5_le
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h6]
  push_cast
  linarith [hl2.1, hl2.2, hl3.1, hl3.2]

/-- **Threshold:** `(1/cRS7r)^(1/(10 − 8.21)) ≤ 10^13110`. -/
theorem cRS7_threshold : (1 / cRS7r) ^ (1 / ((9 : ℝ) - 8.21)) ≤ 10 ^ 13110 := by
  have hpos : 0 < 1 / cRS7r := one_div_pos.mpr cRS7r_pos
  have hl := log_inv_cRS7r_le
  have hl2 := FirstCrossing.log_two_bounds
  have hl5 := log_five_gt
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.rpow_def_of_pos hpos,
    show (10 : ℝ) ^ 13110 = Real.exp (13110 * Real.log 10) by
      rw [show (13110 : ℝ) * Real.log 10 = Real.log ((10 : ℝ) ^ 13110) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]]
  apply Real.exp_le_exp.mpr
  rw [h10, show (1 : ℝ) / ((9 : ℝ) - 8.21) = 100 / 79 by norm_num]
  nlinarith [hl2.1, hl2.2]

/-- Explicit constant, full height, unconditional: `cRS7r / H^8.21 ≤ |a + b log 2 + d log 3|`. -/
theorem log23_explicit_nine (hRS : RosserSchoenfeldPsi) (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cRS7r / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (8.21 : ℝ)
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have h := log23_of_twoLog (by norm_num) cRS7_pos.le (sevenKernel_measure_RS hRS) a b d hne
  refine le_trans ?_ h
  have hH := one_le_height hne
  exact div_le_div_of_nonneg_right cRS7r_le (by positivity)

/-- **Large heights, unconditional:** `H^(−9) ≤ |a + b log 2 + d log 3|` for `H ≥ 10^13110`. -/
theorem log23_large_nine (hRS : RosserSchoenfeldPsi) (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hH : (10 : ℝ) ^ 13110 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(9 : ℝ))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  rpow_neg_le_of_measure cRS7r_pos (by norm_num) (one_le_height hne)
    (log23_explicit_nine hRS a b d hne) (cRS7_threshold.trans hH)

/-- **Large heights, Rhin's convention, unconditional:** exponent `9` for
`max(|b|,|d|) ≥ 10^13110`. -/
theorem log23_large_rhin_nine (hRS : RosserSchoenfeldPsi) (a b d : ℤ) (hH : (10 : ℝ) ^ 13110 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(9 : ℝ)) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H' := max |(b : ℝ)| |(d : ℝ)| with hH'
  set Λ := (a : ℝ) + b * Real.log 2 + d * Real.log 3 with hΛ
  have h10 : (1 : ℝ) ≤ 10 ^ 13110 := one_le_pow₀ (by norm_num)
  have hH1 : (1 : ℝ) ≤ H' := le_trans h10 hH
  have hthr := cRS7_threshold.trans hH
  clear h10 hH
  by_cases hbig : 1 ≤ |Λ|
  · have : H' ^ (-(9 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH1 (by norm_num)
    linarith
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
    have t2 : |(b : ℝ) * Real.log 2 + d * Real.log 3|
        ≤ |(b : ℝ)| * Real.log 2 + |(d : ℝ)| * Real.log 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hl2p, abs_of_nonneg hl3p]
    have t3 : |(b : ℝ)| * Real.log 2 ≤ H' * (7 / 10) := mul_le_mul hb hl2 hl2p (by linarith)
    have t4 : |(d : ℝ)| * Real.log 3 ≤ H' * (11 / 10) :=
      mul_le_mul hd hl3 hl3p (by linarith)
    linarith
  set H := max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) with hHdef
  have hHH : H ≤ 3 * H' := max_le ha (by rw [← hH']; linarith)
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨-, hb0, hd0⟩ := hc
    have : H' = 0 := by rw [hH', hb0, hd0]; simp
    linarith
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one (one_le_height hne)
  have hm := log23_of_twoLog (by norm_num) cRS7_pos.le (sevenKernel_measure_RS hRS) a b d hne
  have hc' : 0 ≤ cRS7 / 3 ^ (8.21 : ℝ) := (div_pos cRS7_pos (by positivity)).le
  have hm' : cRS7r / H' ^ (8.21 : ℝ) ≤ |Λ| :=
    (div_rpow_three_le hc' (by norm_num) (by linarith) hHpos hHH).trans hm
  exact rpow_neg_le_of_measure cRS7r_pos (by norm_num) hH1 hm' hthr

end CollatzMoonshot.FrontA.TwoLog
