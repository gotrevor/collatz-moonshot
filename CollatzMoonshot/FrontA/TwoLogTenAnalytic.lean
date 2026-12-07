/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogElevenMeasure

/-!
# The seven-factor kernel at the elementary rate with a small constant

`sevenKernel_measure_elementary` used `lcmUpto N ≤ e^330034·e^(1.10667N)`; with
`ChebyshevElem.lcmUpto_le_small` (`e^33`) the same kernel gives exponent `9.69` with
`log(1/c) ≤ 24580` in Rhin's height (`log_inv_cE7_le`), hence `H^(−10)` for `H ≥ 10^34500`
(`cE7_threshold`, `log23_large_ten`, `log23_large_rhin_ten`), with no hypothesis.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

-- v4.36 non-module `Real` whnf depth (see `TwoLogTwentyMeasure`).
set_option maxRecDepth 20000

/-- **Seven-factor kernel, elementary rate, small constant: exponent `9.69`.**  Sharp exponent at
these rational rates: `9.673`; the certified log bounds need `9.6861`. -/
theorem sevenKernel_measure_elem_small (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * (Real.exp 33 * 1) * ((Real.exp (33.2 / 30) * (93 / 5)) ^ 2000) ^ (2 + 1) *
          (6 * (Real.exp 33 * 1)) ^ (9.69 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (9.69 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hl5 := log_five_gt
  have ha := log_500_109_ge
  have hg : (33.2 / 30 : ℝ) < Real.log (500 / 109) := by linarith [hl2.1, hl2.2, hl3.1, hl3.2]
  obtain ⟨hγa, hγb⟩ := sevenKernel_rate_ok (33.2 / 30) hg (by norm_num)
  refine kernel_measure sevenKernel 2000 (by norm_num)
    (fun t => (sevenKernel_map_real_natDegree t).le)
    (fun t => by rw [sevenKernel_map_real_natDegree]; simp only [sevenIndex]; omega)
    (fun t j => sevenKernel_content t j)
    (Real.exp 33) 1 (Real.exp (33.2 / 30)) (109 / 500) (93 / 5) 9.69
    (Real.one_le_exp (by norm_num)) le_rfl (by norm_num) hγa hγb (Real.exp_pos _)
    sevenKernel_rem₁ sevenKernel_rem₂ sevenKernel_cen sevenKernel_det
    (fun t => ChebyshevElem.lcmUpto_le_small _) ?_ p q r h
  exact sevenKernel_exponent_ok _ _ (by linarith [hl2.1, hl2.2, hl3.1, hl3.2]) (by norm_num)

noncomputable def cE7 : ℝ :=
  1 / (2 * (Real.exp 33 * 1) * ((Real.exp (33.2 / 30) * (93 / 5)) ^ 2000) ^ (2 + 1) *
    (6 * (Real.exp 33 * 1)) ^ (9.69 : ℝ))

/-- The constant in Rhin's height. -/
noncomputable def cE7r : ℝ := cE7 / 3 ^ (9.69 : ℝ) / 3 ^ (9.69 : ℝ)

theorem cE7_pos : 0 < cE7 := by unfold cE7; positivity

theorem cE7r_pos : 0 < cE7r := by unfold cE7r; have := cE7_pos; positivity

theorem cE7r_le : cE7r ≤ cE7 / 3 ^ (9.69 : ℝ) := by
  unfold cE7r
  have h0 : 0 ≤ cE7 / 3 ^ (9.69 : ℝ) := by have := cE7_pos; positivity
  exact div_le_self h0 (Real.one_le_rpow (by norm_num) (by norm_num))

/-- `log(1/cE7r) ≤ 24580` (numerically `24571.1`). -/
theorem log_inv_cE7_le : Real.log (1 / cE7r) ≤ 24580 := by
  have hP : 1 / cE7r = 2 * Real.exp 33 * (Real.exp (33.2 / 30) * (93 / 5)) ^ 6000
      * (6 * Real.exp 33) ^ (9.69 : ℝ) * (3 : ℝ) ^ (9.69 : ℝ) * (3 : ℝ) ^ (9.69 : ℝ) := by
    unfold cE7r cE7
    simp only [mul_one]
    have h6p : (0 : ℝ) < (6 * Real.exp 33) ^ (9.69 : ℝ) := by positivity
    have h3p : (0 : ℝ) < (3 : ℝ) ^ (9.69 : ℝ) := by positivity
    have hEp : Real.exp 33 ≠ 0 := (Real.exp_pos _).ne'
    have hGp : (0 : ℝ) < Real.exp (33.2 / 30) * (93 / 5) := by positivity
    generalize Real.exp (33.2 / 30) * (93 / 5) = G at hGp ⊢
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

/-- **Threshold:** `(1/cE7r)^(1/(10 − 9.69)) ≤ 10^34500`. -/
theorem cE7_threshold : (1 / cE7r) ^ (1 / ((10 : ℝ) - 9.69)) ≤ 10 ^ 34500 := by
  have hpos : 0 < 1 / cE7r := one_div_pos.mpr cE7r_pos
  have hl := log_inv_cE7_le
  have hl2 := FirstCrossing.log_two_bounds
  have hl5 := log_five_gt
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.rpow_def_of_pos hpos,
    show (10 : ℝ) ^ 34500 = Real.exp (34500 * Real.log 10) by
      rw [show (34500 : ℝ) * Real.log 10 = Real.log ((10 : ℝ) ^ 34500) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]]
  apply Real.exp_le_exp.mpr
  rw [h10, show (1 : ℝ) / ((10 : ℝ) - 9.69) = 100 / 31 by norm_num]
  nlinarith [hl2.1, hl2.2]

/-- Explicit constant, full height, unconditional: `cE7r / H^9.69 ≤ |a + b log 2 + d log 3|`. -/
theorem log23_explicit_ten (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cE7r / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (9.69 : ℝ)
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have h := log23_of_twoLog (by norm_num) cE7_pos.le sevenKernel_measure_elem_small a b d hne
  refine le_trans ?_ h
  have hH := one_le_height hne
  exact div_le_div_of_nonneg_right cE7r_le (by positivity)

/-- **Large heights, unconditional:** `H^(−10) ≤ |a + b log 2 + d log 3|` for `H ≥ 10^34500`. -/
theorem log23_large_ten (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hH : (10 : ℝ) ^ 34500 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(10 : ℝ))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  rpow_neg_le_of_measure cE7r_pos (by norm_num) (one_le_height hne)
    (log23_explicit_ten a b d hne) (cE7_threshold.trans hH)

/-- **Large heights, Rhin's convention, unconditional:** exponent `10` for
`max(|b|,|d|) ≥ 10^34500`. -/
theorem log23_large_rhin_ten (a b d : ℤ) (hH : (10 : ℝ) ^ 34500 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(10 : ℝ)) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H' := max |(b : ℝ)| |(d : ℝ)| with hH'
  set Λ := (a : ℝ) + b * Real.log 2 + d * Real.log 3 with hΛ
  have h10 : (1 : ℝ) ≤ 10 ^ 34500 := one_le_pow₀ (by norm_num)
  have hH1 : (1 : ℝ) ≤ H' := le_trans h10 hH
  have hthr := cE7_threshold.trans hH
  clear h10 hH
  by_cases hbig : 1 ≤ |Λ|
  · have : H' ^ (-(10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH1 (by norm_num)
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
  have hm := log23_of_twoLog (by norm_num) cE7_pos.le sevenKernel_measure_elem_small a b d hne
  have hc' : 0 ≤ cE7 / 3 ^ (9.69 : ℝ) := (div_pos cE7_pos (by positivity)).le
  have hm' : cE7r / H' ^ (9.69 : ℝ) ≤ |Λ| :=
    (div_rpow_three_le hc' (by norm_num) (by linarith) hHpos hHH).trans hm
  exact rpow_neg_le_of_measure cE7r_pos (by norm_num) hH1 hm' hthr

/-! ### Splitting at a threshold (keeps literal powers out of the final elaboration) -/

theorem allHeight_of_split {μ T : ℝ}
    (hlarge : ∀ a b d : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) →
      T ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) →
      (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-μ) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3|)
    (hsmall : ∀ a b d : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) →
      2 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) → max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) ≤ T →
      (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-μ) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3|) :
    AllHeightLog23Measure μ := by
  intro a b d hne hH2
  rcases le_total T (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) with h | h
  · exact hlarge a b d hne h
  · exact hsmall a b d hne hH2 h

theorem rhinHeight_of_split {μ T : ℝ}
    (hlarge : ∀ a b d : ℤ, T ≤ max |(b : ℝ)| |(d : ℝ)| →
      (max |(b : ℝ)| |(d : ℝ)|) ^ (-μ) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3|)
    (hsmall : ∀ a b d : ℤ, 2 ≤ max |(b : ℝ)| |(d : ℝ)| → max |(b : ℝ)| |(d : ℝ)| ≤ T →
      (max |(b : ℝ)| |(d : ℝ)|) ^ (-μ) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3|) :
    RhinHeightLog23Measure μ := by
  intro a b d hH2
  rcases le_total T (max |(b : ℝ)| |(d : ℝ)|) with h | h
  · exact hlarge a b d h
  · exact hsmall a b d hH2 h

end CollatzMoonshot.FrontA.TwoLog
