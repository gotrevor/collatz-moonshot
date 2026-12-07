/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogTwentyMeasure
import CollatzMoonshot.FrontA.ChebyshevSmall
import CollatzMoonshot.FrontA.TwoLogLatticeWide

/-!
# Exponent `11` for every height `H ≥ 2`, with no hypothesis

Rhin 1987, Proposition (7) (`RhinProp7`): `|a + b log 2 + d log 3| ≥ H'^(−13.3)` for every
`H' = max(|b|,|d|) ≥ 2`.  Here the same with exponent `11`, machine-checked end to end with no
cited input (the denominator bound is Chebyshev 1852 with a computed base case,
`ChebyshevElem.lcmUpto_le_small`):

* `twentyKernel_measure_elem`: the weight-`20` kernel at the elementary rate
  `lcm(1..N) ≤ e^33·e^(1.10667N)` gives exponent `10.45` with an explicit constant;
* `log_inv_cE11_le`: `log(1/c) ≤ 900` for the Rhin-height constant `cE11`;
  `cE11_threshold`: `(1/c)^(1/0.55) ≤ 10^715`;
* `log23_large_elem`, `log23_large_rhin_elem`: exponent `11` for `H ≥ 10^715`;
* `log23_range_eleven(_rhin)` (`TwoLogLatticeWide`): exponent `11` for `2 ≤ H ≤ 10^715`;
* **`allHeight_measure_eleven : AllHeightLog23Measure 11`**,
  **`rhinHeight_measure_eleven : RhinHeightLog23Measure 11`** (`UnconditionalRhinImprovement`),
  and `rhinProp7_unconditional : RhinProp7`.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

/-- **Rhin's Proposition (7) improved to exponent `11`, unconditionally** (Rhin's height). -/
def UnconditionalRhinImprovement : Prop := RhinHeightLog23Measure 11

/-- **The weight-`20` kernel at the elementary Chebyshev rate, exponent `10.45`.**
Exponent at these rates: `(33.2/30 + log 18)/(log(5000/1127) − 33.2/30) = 10.430`. -/
theorem twentyKernel_measure_elem (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * (Real.exp 33 * 1) * ((Real.exp (33.2 / 30) * 18) ^ 40) ^ (2 + 1)
          * (6 * (Real.exp 33 * 1)) ^ (10.45 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (10.45 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hl5 := log_five_gt
  have ha := log_5000_1127_ge
  have h18 := log_eighteen_eq
  have hγ : 0 < Real.exp (33.2 / 30) := Real.exp_pos _
  have e1 : Real.log (Real.exp (33.2 / 30) * 18) = 33.2 / 30 + Real.log 18 := by
    rw [Real.log_mul hγ.ne' (by norm_num : (18 : ℝ) ≠ 0), Real.log_exp]
  have e2 : Real.log (Real.exp (33.2 / 30) * (1127 / 5000))
      = 33.2 / 30 - Real.log (5000 / 1127) := by
    rw [Real.log_mul hγ.ne' (by norm_num : (1127 / 5000 : ℝ) ≠ 0), Real.log_exp,
      show (1127 / 5000 : ℝ) = (5000 / 1127)⁻¹ by norm_num, Real.log_inv]; ring
  have hγa : Real.exp (33.2 / 30) * (1127 / 5000) < 1 := by
    have hpos : 0 < Real.exp (33.2 / 30) * (1127 / 5000) := by positivity
    rw [← Real.log_neg_iff hpos, e2]
    linarith [hl2.1, hl2.2, hl3.1, hl3.2]
  have hγb : 1 ≤ Real.exp (33.2 / 30) * 18 := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 33.2 / 30 by norm_num); nlinarith
  refine kernel_measure twentyKernel 40 (by norm_num)
    (fun t => (twentyKernel_map_real_natDegree t).le)
    (fun t => by rw [twentyKernel_map_real_natDegree]; simp only [twentyIndex]; omega)
    (fun t j => twentyKernel_content t j)
    (Real.exp 33) 1 (Real.exp (33.2 / 30)) (1127 / 5000) 18 10.45
    (Real.one_le_exp (by norm_num)) le_rfl (by norm_num) hγa hγb hγ
    twentyKernel_rem₁ twentyKernel_rem₂ twentyKernel_cen twentyKernel_det
    (fun t => ChebyshevElem.lcmUpto_le_small _) ?_ p q r h
  rw [e1, one_div, Real.log_inv, e2, h18]
  linarith [hl2.1, hl2.2, hl3.1, hl3.2]

/-- The explicit constant of the weight-`20` kernel at the elementary rate. -/
noncomputable def cE20 : ℝ :=
  1 / (2 * (Real.exp 33 * 1) * ((Real.exp (33.2 / 30) * 18) ^ 40) ^ (2 + 1)
    * (6 * (Real.exp 33 * 1)) ^ (10.45 : ℝ))

/-- The constant in Rhin's height (two basis changes' worth of `3^μ`). -/
noncomputable def cE11 : ℝ := cE20 / 3 ^ (10.45 : ℝ) / 3 ^ (10.45 : ℝ)

theorem cE20_pos : 0 < cE20 := by unfold cE20; positivity

theorem cE11_pos : 0 < cE11 := by unfold cE11; have := cE20_pos; positivity

theorem cE11_le : cE11 ≤ cE20 / 3 ^ (10.45 : ℝ) := by
  unfold cE11
  have h0 : 0 ≤ cE20 / 3 ^ (10.45 : ℝ) := by have := cE20_pos; positivity
  exact div_le_self h0 (Real.one_le_rpow (by norm_num) (by norm_num))

/-- `log(1/cE11) ≤ 900` (numerically `899.87`). -/
theorem log_inv_cE11_le : Real.log (1 / cE11) ≤ 900 := by
  have hP : 1 / cE11 = 2 * Real.exp 33 * (Real.exp (33.2 / 30) * 18) ^ 120
      * (6 * Real.exp 33) ^ (10.45 : ℝ) * (3 : ℝ) ^ (10.45 : ℝ) * (3 : ℝ) ^ (10.45 : ℝ) := by
    unfold cE11 cE20
    simp only [mul_one]
    have h6p : (0 : ℝ) < (6 * Real.exp 33) ^ (10.45 : ℝ) := by positivity
    have h3p : (0 : ℝ) < (3 : ℝ) ^ (10.45 : ℝ) := by positivity
    have hEp : Real.exp 33 ≠ 0 := (Real.exp_pos _).ne'
    have hγp : Real.exp (33.2 / 30) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    ring
  rw [hP]
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Real.log_exp]
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have h18 := log_eighteen_eq
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h18, h6]
  push_cast
  linarith [hl2.1, hl2.2, hl3.1, hl3.2]

/-- **Threshold:** `(1/cE11)^(1/(11 − 10.45)) ≤ 10^715`. -/
theorem cE11_threshold : (1 / cE11) ^ (1 / ((11 : ℝ) - 10.45)) ≤ 10 ^ 715 := by
  have hpos : 0 < 1 / cE11 := one_div_pos.mpr cE11_pos
  have hl := log_inv_cE11_le
  have hl2 := FirstCrossing.log_two_bounds
  have hl5 := log_five_gt
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.rpow_def_of_pos hpos,
    show (10 : ℝ) ^ 715 = Real.exp (715 * Real.log 10) by
      rw [show (715 : ℝ) * Real.log 10 = Real.log ((10 : ℝ) ^ 715) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]]
  apply Real.exp_le_exp.mpr
  rw [h10, show (1 : ℝ) / ((11 : ℝ) - 10.45) = 20 / 11 by norm_num]
  nlinarith [hl2.1, hl2.2]

/-- **Explicit constant, standard basis, unconditional:** `cE11 / H^10.45 ≤ |a + b log 2 + d log 3|`
(full height). -/
theorem log23_explicit_elem (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cE11 / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (10.45 : ℝ)
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have h := log23_of_twoLog (by norm_num) cE20_pos.le twentyKernel_measure_elem a b d hne
  refine le_trans ?_ h
  have hH := one_le_height hne
  exact div_le_div_of_nonneg_right cE11_le (by positivity)

/-- **Large heights, unconditional:** `H^(−11) ≤ |a + b log 2 + d log 3|` for `H ≥ 10^715`. -/
theorem log23_large_elem (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hH : (10 : ℝ) ^ 715 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(11 : ℝ))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  rpow_neg_le_of_measure cE11_pos (by norm_num) (one_le_height hne)
    (log23_explicit_elem a b d hne) (cE11_threshold.trans hH)

/-- **Large heights, Rhin's convention, unconditional:** `max(|b|,|d|)^(−11) ≤ |a + b log 2 + d log 3|`
when `max(|b|,|d|) ≥ 10^715`. -/
theorem log23_large_rhin_elem (a b d : ℤ) (hH : (10 : ℝ) ^ 715 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(11 : ℝ)) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H' := max |(b : ℝ)| |(d : ℝ)| with hH'
  set Λ := (a : ℝ) + b * Real.log 2 + d * Real.log 3 with hΛ
  have h10 : (1 : ℝ) ≤ 10 ^ 715 := one_le_pow₀ (by norm_num)
  have hH1 : (1 : ℝ) ≤ H' := le_trans h10 hH
  have hthr := cE11_threshold.trans hH
  clear h10 hH
  by_cases hbig : 1 ≤ |Λ|
  · have : H' ^ (-(11 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH1 (by norm_num)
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
  have hm := log23_of_twoLog (by norm_num) cE20_pos.le twentyKernel_measure_elem a b d hne
  have hc' : 0 ≤ cE20 / 3 ^ (10.45 : ℝ) := (div_pos cE20_pos (by positivity)).le
  have hm' : cE11 / H' ^ (10.45 : ℝ) ≤ |Λ| :=
    (div_rpow_three_le hc' (by norm_num) (by linarith) hHpos hHH).trans hm
  exact rpow_neg_le_of_measure cE11_pos (by norm_num) hH1 hm' hthr

set_option maxRecDepth 20000 in
/-- **Result: exponent `11` for every height `H ≥ 2`, unconditionally** (full height
`H = max(|a|,|b|,|d|)`). -/
theorem allHeight_measure_eleven : AllHeightLog23Measure 11 := by
  intro a b d hne hH2
  by_cases hbig : (10 : ℝ) ^ 715 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)
  · exact log23_large_elem a b d hne hbig
  · exact log23_range_eleven a b d hne hH2 (not_le.mp hbig).le

set_option maxRecDepth 20000 in
/-- **Result, Rhin's convention: exponent `11` for every `H' = max(|b|,|d|) ≥ 2`,
unconditionally.**  Rhin 1987, Proposition (7), has `13.3` (`rhinProp7_unconditional`). -/
theorem rhinHeight_measure_eleven : UnconditionalRhinImprovement := by
  intro a b d hH2
  by_cases hbig : (10 : ℝ) ^ 715 ≤ max |(b : ℝ)| |(d : ℝ)|
  · exact log23_large_rhin_elem a b d hbig
  · exact log23_range_eleven_rhin a b d hH2 (not_le.mp hbig).le

/-- Rhin's Proposition (7), recovered with no hypothesis. -/
theorem rhinProp7_unconditional : RhinProp7 :=
  RhinHeightLog23Measure.mono rhinHeight_measure_eleven (by norm_num)

end CollatzMoonshot.FrontA.TwoLog
