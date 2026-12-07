/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogNineElem

/-!
# The seven-factor kernel at rate `1.043`, exponent `17/2` for large heights

At an unconditional `lcm` rate `g = 1.043` (the period-2310 staircase certificate,
`ChebyshevStair2310b`) the seven-factor kernel has exponent `8.27`
(`sevenKernel_measure_1043`, sharp value `8.2680`), and in Rhin's height the constant satisfies
`log(1/c) ≤ 23840` (`log_inv_cE85r_le`, numerically `23830.7`).  So `H^(−17/2)` holds for
`H ≥ 10^45200` (`log23_large_eightHalf`, `log23_large_rhin_eightHalf`).

Everything here takes the rate as a hypothesis `LcmRate 1.043`; the headline module
`TwoLogEightHalf` supplies it.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

set_option maxRecDepth 20000

/-- **Seven-factor kernel at rate `1.043`: exponent `8.27`.** -/
theorem sevenKernel_measure_1043 (hr : LcmRate 1.043) (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * (1 * 1) * ((Real.exp 1.043 * (93 / 5)) ^ 2000) ^ (2 + 1) *
          (6 * (1 * 1)) ^ (8.27 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (8.27 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hl5 := log_five_gt
  have ha := log_500_109_ge
  have hg : (1.043 : ℝ) < Real.log (500 / 109) := by linarith [hl2.1, hl2.2, hl3.1, hl3.2]
  exact sevenKernel_measure_of_rate 1.043 8.27 hr (by norm_num) hg
    (by linarith [hl2.1, hl2.2, hl3.1, hl3.2]) (by norm_num) p q r h

noncomputable def cE85 : ℝ :=
  1 / (2 * (1 * 1) * ((Real.exp 1.043 * (93 / 5)) ^ 2000) ^ (2 + 1) * (6 * (1 * 1)) ^ (8.27 : ℝ))

/-- The constant in Rhin's height. -/
noncomputable def cE85r : ℝ := cE85 / 3 ^ (8.27 : ℝ) / 3 ^ (8.27 : ℝ)

theorem cE85_pos : 0 < cE85 := by unfold cE85; positivity

theorem cE85r_pos : 0 < cE85r := by unfold cE85r; have := cE85_pos; positivity

theorem cE85r_le : cE85r ≤ cE85 / 3 ^ (8.27 : ℝ) := by
  unfold cE85r
  have h0 : 0 ≤ cE85 / 3 ^ (8.27 : ℝ) := by have := cE85_pos; positivity
  exact div_le_self h0 (Real.one_le_rpow (by norm_num) (by norm_num))

/-- `log(1/cE85r) ≤ 23840` (numerically `23830.7`). -/
theorem log_inv_cE85r_le : Real.log (1 / cE85r) ≤ 23840 := by
  have hP : 1 / cE85r = 2 * (Real.exp 1.043 * (93 / 5)) ^ 6000
      * (6 : ℝ) ^ (8.27 : ℝ) * (3 : ℝ) ^ (8.27 : ℝ) * (3 : ℝ) ^ (8.27 : ℝ) := by
    unfold cE85r cE85
    simp only [mul_one]
    have h6p : (0 : ℝ) < (6 : ℝ) ^ (8.27 : ℝ) := by positivity
    have h3p : (0 : ℝ) < (3 : ℝ) ^ (8.27 : ℝ) := by positivity
    have hGp : (0 : ℝ) < Real.exp 1.043 * (93 / 5) := by positivity
    generalize Real.exp 1.043 * (93 / 5) = G at hGp ⊢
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

/-- **Threshold:** `(1/cE85r)^(1/(17/2 − 8.27)) ≤ 10^45200`. -/
theorem cE85_threshold : (1 / cE85r) ^ (1 / ((8.5 : ℝ) - 8.27)) ≤ 10 ^ 45200 := by
  have hpos : 0 < 1 / cE85r := one_div_pos.mpr cE85r_pos
  have hl := log_inv_cE85r_le
  have hl2 := FirstCrossing.log_two_bounds
  have hl5 := log_five_gt
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.rpow_def_of_pos hpos,
    show (10 : ℝ) ^ 45200 = Real.exp (45200 * Real.log 10) by
      rw [show (45200 : ℝ) * Real.log 10 = Real.log ((10 : ℝ) ^ 45200) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]]
  apply Real.exp_le_exp.mpr
  rw [h10, show (1 : ℝ) / ((8.5 : ℝ) - 8.27) = 100 / 23 by norm_num]
  nlinarith [hl2.1, hl2.2]

/-- Explicit constant, full height: `cE85r / H^8.27 ≤ |a + b log 2 + d log 3|`. -/
theorem log23_explicit_eightHalf (hr : LcmRate 1.043) (a b d : ℤ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cE85r / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (8.27 : ℝ)
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have h := log23_of_twoLog (by norm_num) cE85_pos.le (sevenKernel_measure_1043 hr) a b d hne
  refine le_trans ?_ h
  have hH := one_le_height hne
  exact div_le_div_of_nonneg_right cE85r_le (by positivity)

/-- **Large heights:** `H^(−17/2) ≤ |a + b log 2 + d log 3|` for `H ≥ 10^45200`. -/
theorem log23_large_eightHalf (hr : LcmRate 1.043) (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hH : (10 : ℝ) ^ 45200 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(8.5 : ℝ))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  rpow_neg_le_of_measure cE85r_pos (by norm_num) (one_le_height hne)
    (log23_explicit_eightHalf hr a b d hne) (cE85_threshold.trans hH)

/-- **Large heights, Rhin's convention:** exponent `17/2` for `max(|b|,|d|) ≥ 10^45200`. -/
theorem log23_large_rhin_eightHalf (hr : LcmRate 1.043) (a b d : ℤ)
    (hH : (10 : ℝ) ^ 45200 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(8.5 : ℝ)) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H' := max |(b : ℝ)| |(d : ℝ)| with hH'
  set Λ := (a : ℝ) + b * Real.log 2 + d * Real.log 3 with hΛ
  have h10 : (1 : ℝ) ≤ 10 ^ 45200 := one_le_pow₀ (by norm_num)
  have hH1 : (1 : ℝ) ≤ H' := le_trans h10 hH
  have hthr := cE85_threshold.trans hH
  clear h10 hH
  by_cases hbig : 1 ≤ |Λ|
  · have : H' ^ (-(8.5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH1 (by norm_num)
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
  have hm := log23_of_twoLog (by norm_num) cE85_pos.le (sevenKernel_measure_1043 hr) a b d hne
  have hc' : 0 ≤ cE85 / 3 ^ (8.27 : ℝ) := (div_pos cE85_pos (by positivity)).le
  have hm' : cE85r / H' ^ (8.27 : ℝ) ≤ |Λ| :=
    (div_rpow_three_le hc' (by norm_num) (by linarith) hHpos hHH).trans hm
  exact rpow_neg_le_of_measure cE85r_pos (by norm_num) hH1 hm' hthr

end CollatzMoonshot.FrontA.TwoLog
