/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelTwenty
import CollatzMoonshot.FrontA.TwoLogAllHeight
import CollatzMoonshot.FrontA.TwoLogLattice

/-!
# Exponent `10` for every height `H ≥ 2` (Rhin's form), under Rosser–Schoenfeld

* `twentyKernel_measure_RS`: the weight-`20` kernel gives
  `c₂₀ / H^8.75 ≤ |p + q·log(3/2) + r·log(4/3)|` with
  `c₂₀ = 1/(2·(e^1.03883·18)^120·6^8.75)` (`log(1/c₂₀) ≈ 487`), under `RosserSchoenfeldPsi`;
* `log23_large_RS`: hence `|a + b·log 2 + d·log 3| ≥ H^(−10)` for `H ≥ 10^174`;
* `log23_finite_range` (`TwoLogLattice`, unconditional): the same for `2 ≤ H ≤ 10^174`;
* **`rhinImprovementRS : RhinImprovementRS`**: exponent `10` for all `H ≥ 2` (full height),
  conditional only on Rosser–Schoenfeld's `ψ(x) ≤ 1.03883x`;
* **`rhinHeight_measure_RS`**: the same exponent `10` in Rhin's own height
  `H' = max(|b|,|d|) ≥ 2` (Rhin 1987, Proposition (7), has `13.3`: `RhinProp7`).
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

/-- `log(5000/1127) ≥ log(40/9) + 1 − 45080/45000`. -/
theorem log_5000_1127_ge :
    3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 + (1 - 45080 / 45000)
      ≤ Real.log (5000 / 1127) := by
  have h409 : Real.log (40 / 9) = 3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (40 : ℝ) = 2 ^ (3 : ℕ) * 5 by norm_num, show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have h : Real.log (5000 / 1127) = Real.log (40 / 9) + Real.log (45000 / 45080) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 : 1 - (45000 / 45080 : ℝ)⁻¹ ≤ Real.log (45000 / 45080) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [h, ← h409]
  have : (45000 / 45080 : ℝ)⁻¹ = 45080 / 45000 := by norm_num
  rw [this] at h2
  linarith

theorem log_eighteen_eq : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
  rw [show (18 : ℝ) = 2 * 3 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]; push_cast; ring

/-- **The weight-`20` kernel, exponent `8.75`, explicit constant, under Rosser–Schoenfeld.**
Exponent at these rational rates: `(1.03883 + log 18)/(log(5000/1127) − 1.03883) = 8.711`. -/
theorem twentyKernel_measure_RS (hRS : RosserSchoenfeldPsi) (p q r : ℤ)
    (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * (1 * 1) * ((Real.exp 1.03883 * 18) ^ 40) ^ (2 + 1) * (6 * (1 * 1)) ^ (8.75 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (8.75 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hl5 := log_five_gt
  have ha := log_5000_1127_ge
  have h18 := log_eighteen_eq
  have hγ : 0 < Real.exp 1.03883 := Real.exp_pos _
  have e1 : Real.log (Real.exp 1.03883 * 18) = 1.03883 + Real.log 18 := by
    rw [Real.log_mul hγ.ne' (by norm_num : (18 : ℝ) ≠ 0), Real.log_exp]
  have e2 : Real.log (Real.exp 1.03883 * (1127 / 5000)) = 1.03883 - Real.log (5000 / 1127) := by
    rw [Real.log_mul hγ.ne' (by norm_num : (1127 / 5000 : ℝ) ≠ 0), Real.log_exp,
      show (1127 / 5000 : ℝ) = (5000 / 1127)⁻¹ by norm_num, Real.log_inv]; ring
  have hγa : Real.exp 1.03883 * (1127 / 5000) < 1 := by
    have hpos : 0 < Real.exp 1.03883 * (1127 / 5000) := by positivity
    rw [← Real.log_neg_iff hpos, e2]
    linarith [hl2.1, hl2.2, hl3.1, hl3.2]
  have hγb : 1 ≤ Real.exp 1.03883 * 18 := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 1.03883 by norm_num); nlinarith
  refine kernel_measure twentyKernel 40 (by norm_num)
    (fun t => (twentyKernel_map_real_natDegree t).le)
    (fun t => by rw [twentyKernel_map_real_natDegree]; simp only [twentyIndex]; omega)
    (fun t j => twentyKernel_content t j)
    1 1 (Real.exp 1.03883) (1127 / 5000) 18 8.75
    le_rfl le_rfl (by norm_num) hγa hγb hγ
    twentyKernel_rem₁ twentyKernel_rem₂ twentyKernel_cen twentyKernel_det
    (fun t => lcmUpto_le_of_RS hRS _) ?_ p q r h
  rw [e1, one_div, Real.log_inv, e2, h18]
  linarith [hl2.1, hl2.2, hl3.1, hl3.2]

/-- The explicit constant of the weight-`20` kernel. -/
noncomputable def cRS20 : ℝ :=
  1 / (2 * (1 * 1) * ((Real.exp 1.03883 * 18) ^ 40) ^ (2 + 1) * (6 * (1 * 1)) ^ (8.75 : ℝ))

theorem cRS20_pos : 0 < cRS20 := by unfold cRS20; positivity

/-- **Explicit constant in the standard basis:** `cRS20/3^8.75 / H^8.75 ≤ |a + b log 2 + d log 3|`. -/
theorem log23_explicit_RS20 (hRS : RosserSchoenfeldPsi) (a b d : ℤ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cRS20 / 3 ^ (8.75 : ℝ) / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (8.75 : ℝ)
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  log23_of_twoLog (by norm_num) cRS20_pos.le (twentyKernel_measure_RS hRS) a b d hne

/-- `e^1.03883 ≤ 2.83` (`e < 2.7182818286`, `e^y ≤ 1/(1−y)`). -/
theorem exp_103883_le : Real.exp 1.03883 ≤ 283 / 100 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (0.03883 : ℝ) ≤ 1 / (1 - 0.03883) := by
    have := Real.add_one_le_exp (-(0.03883 : ℝ))
    rw [Real.exp_neg] at this
    have hp := Real.exp_pos (0.03883 : ℝ)
    rw [le_div_iff₀ (by norm_num)]
    have : (1 - 0.03883 : ℝ) ≤ (Real.exp 0.03883)⁻¹ := by linarith
    calc Real.exp 0.03883 * (1 - 0.03883) ≤ Real.exp 0.03883 * (Real.exp 0.03883)⁻¹ :=
          mul_le_mul_of_nonneg_left this hp.le
      _ = 1 := mul_inv_cancel₀ hp.ne'
  have e : Real.exp 1.03883 = Real.exp 1 * Real.exp 0.03883 := by
    rw [← Real.exp_add]; norm_num
  rw [e]
  have hp1 := Real.exp_pos 1
  have hp2 := Real.exp_pos (0.03883 : ℝ)
  calc Real.exp 1 * Real.exp 0.03883 ≤ 2.7182818286 * (1 / (1 - 0.03883)) :=
        mul_le_mul h1.le h2 hp2.le (by norm_num)
    _ ≤ 283 / 100 := by norm_num

/-- `1/(cRS20/3^8.75) ≤ 10^217`. -/
theorem inv_cRS20_le : 1 / (cRS20 / 3 ^ (8.75 : ℝ)) ≤ 10 ^ 217 := by
  have hE := exp_103883_le
  have hE0 := Real.exp_pos (1.03883 : ℝ)
  have h6 : (6 : ℝ) ^ (8.75 : ℝ) * 3 ^ (8.75 : ℝ) ≤ 18 ^ 9 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num), show (6 : ℝ) * 3 = 18 by norm_num]
    calc (18 : ℝ) ^ (8.75 : ℝ) ≤ 18 ^ ((9 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 18 ^ 9 := Real.rpow_natCast _ _
  have hrw : 1 / (cRS20 / 3 ^ (8.75 : ℝ))
      = 2 * (Real.exp 1.03883 * 18) ^ 120 * ((6 : ℝ) ^ (8.75 : ℝ) * 3 ^ (8.75 : ℝ)) := by
    unfold cRS20
    simp only [mul_one]
    have h6p : (6 : ℝ) ^ (8.75 : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < (6 : ℝ) ^ (8.75 : ℝ)).ne'
    have h3p : (3 : ℝ) ^ (8.75 : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < (3 : ℝ) ^ (8.75 : ℝ)).ne'
    have hEp : Real.exp 1.03883 ≠ 0 := hE0.ne'
    field_simp
    ring
  rw [hrw]
  have hb : (Real.exp 1.03883 * 18) ^ 120 ≤ (283 / 100 * 18 : ℝ) ^ 120 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 120
  have hpos6 : (0 : ℝ) ≤ (6 : ℝ) ^ (8.75 : ℝ) * 3 ^ (8.75 : ℝ) := by positivity
  calc 2 * (Real.exp 1.03883 * 18) ^ 120 * ((6 : ℝ) ^ (8.75 : ℝ) * 3 ^ (8.75 : ℝ))
      ≤ 2 * (283 / 100 * 18 : ℝ) ^ 120 * 18 ^ 9 := by
        have := mul_le_mul hb h6 hpos6 (by positivity)
        nlinarith
    _ ≤ 10 ^ 217 := by norm_num

/-- **Large heights:** `|a + b log 2 + d log 3| ≥ H^(−10)` for `H ≥ 10^174`, under
Rosser–Schoenfeld. -/
theorem log23_large_RS (hRS : RosserSchoenfeldPsi) (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hH : (10 : ℝ) ^ 174 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(10 : ℝ))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have hc : 0 < cRS20 / 3 ^ (8.75 : ℝ) := div_pos cRS20_pos (by positivity)
  refine rpow_neg_le_of_measure hc (by norm_num) (one_le_height hne)
    (log23_explicit_RS20 hRS a b d hne) (le_trans ?_ hH)
  -- `(1/c)^(1/1.25) ≤ (10^217)^0.8 ≤ 10^174`
  have h1 := inv_cRS20_le
  have hpos : 0 ≤ 1 / (cRS20 / 3 ^ (8.75 : ℝ)) := by positivity
  calc (1 / (cRS20 / 3 ^ (8.75 : ℝ))) ^ (1 / ((10 : ℝ) - 8.75))
      ≤ ((10 : ℝ) ^ 217) ^ (1 / ((10 : ℝ) - 8.75)) :=
        Real.rpow_le_rpow hpos h1 (by norm_num)
    _ = (10 : ℝ) ^ ((217 : ℝ) * (1 / ((10 : ℝ) - 8.75))) := by
        rw [show ((10 : ℝ) ^ 217) = (10 : ℝ) ^ ((217 : ℕ) : ℝ) by rw [Real.rpow_natCast],
          ← Real.rpow_mul (by norm_num)]
        norm_num
    _ ≤ (10 : ℝ) ^ (174 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = (10 : ℝ) ^ 174 := by
        rw [show (174 : ℝ) = ((174 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

-- v4.36: non-module file sees `Real` bodies; whnf in elaboration needs the extra depth.
set_option maxRecDepth 20000 in
/-- **Result: exponent `10` for every height `H ≥ 2`** (full height
`H = max(|a|,|b|,|d|)`), conditional only on the cited Rosser–Schoenfeld bound
`ψ(x) ≤ 1.03883x`. -/
theorem rhinImprovementRS : RhinImprovementRS := by
  intro hRS a b d hne hH2
  by_cases hbig : (10 : ℝ) ^ 174 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)
  · exact log23_large_RS hRS a b d hne hbig
  · exact log23_finite_range a b d hne hH2
      ((not_le.mp hbig).le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))

/-! ### Rhin's height convention -/

/-- **Rhin's form of an all-height measure:** with `H' = max(|b|, |d|)` (the coefficients of the
logarithms only), `H'^(−μ) ≤ |a + b·log 2 + d·log 3|` for all integers `a, b, d` with `H' ≥ 2`.
This is the convention of Rhin 1987, Proposition (7) (`H = max(|u₁|, |u₂|) ≥ 2`); it differs from
`AllHeightLog23Measure` (full height). -/
def RhinHeightLog23Measure (μ : ℝ) : Prop :=
  ∀ a b d : ℤ, 2 ≤ max |(b : ℝ)| |(d : ℝ)| →
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-μ) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3|

/-- **Cited (Rhin 1987, Proposition, (7)):** exponent `13.3` in Rhin's height, for all
`H' = max(|u₁|,|u₂|) ≥ 2`.  Read from Rhin 1987 (the Proposition after "En étudiant log(2/3) et log(4/3)"): the height and the condition `H ≥ 2`
are verbatim; the display (7) `|Λ| ≥ H^(−13,3)` and the sentence "La méthode de Baker donne ici
2⁵⁰ au lieu de 13,3" were confirmed from a rendered image of p. 160 (text extraction drops the
superscript, giving "250").  Supersedes the full-height
transcription `RhinExplicit133`, which used the wrong height. -/
def RhinProp7 : Prop := RhinHeightLog23Measure 13.3

theorem RhinHeightLog23Measure.mono {μ μ' : ℝ} (h : RhinHeightLog23Measure μ) (hμ : μ ≤ μ') :
    RhinHeightLog23Measure μ' := by
  intro a b d hH
  refine le_trans ?_ (h a b d hH)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- `1/(c'/3^8.75) ≤ 10^222` for the Rhin-height constant `c' = cRS20/3^8.75`. -/
theorem inv_cRS20_rhin_le : 1 / (cRS20 / 3 ^ (8.75 : ℝ) / 3 ^ (8.75 : ℝ)) ≤ 10 ^ 222 := by
  have h1 := inv_cRS20_le
  have hc : 0 < cRS20 / 3 ^ (8.75 : ℝ) := div_pos cRS20_pos (by positivity)
  have h3 : (3 : ℝ) ^ (8.75 : ℝ) ≤ 3 ^ 9 := by
    calc (3 : ℝ) ^ (8.75 : ℝ) ≤ 3 ^ ((9 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 3 ^ 9 := Real.rpow_natCast _ _
  have h3p : (0 : ℝ) < (3 : ℝ) ^ (8.75 : ℝ) := by positivity
  have e : 1 / (cRS20 / 3 ^ (8.75 : ℝ) / 3 ^ (8.75 : ℝ))
      = (3 : ℝ) ^ (8.75 : ℝ) * (1 / (cRS20 / 3 ^ (8.75 : ℝ))) := by
    field_simp
  rw [e]
  have hpos : 0 ≤ 1 / (cRS20 / 3 ^ (8.75 : ℝ)) := by positivity
  calc (3 : ℝ) ^ (8.75 : ℝ) * (1 / (cRS20 / 3 ^ (8.75 : ℝ))) ≤ 3 ^ 9 * 10 ^ 217 :=
        mul_le_mul h3 h1 hpos (by positivity)
    _ ≤ 10 ^ 222 := by norm_num

/-- **Large heights, Rhin's convention:** `max(|b|,|d|)^(−10) ≤ |a + b log 2 + d log 3|` when
`max(|b|,|d|) ≥ 10^178`, under Rosser–Schoenfeld. -/
theorem log23_large_rhin_RS (hRS : RosserSchoenfeldPsi) (a b d : ℤ)
    (hH : (10 : ℝ) ^ 178 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(10 : ℝ)) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H' := max |(b : ℝ)| |(d : ℝ)| with hH'
  set Λ := (a : ℝ) + b * Real.log 2 + d * Real.log 3 with hΛ
  have h10 : (1 : ℝ) ≤ 10 ^ 178 := one_le_pow₀ (by norm_num)
  have hH1 : (1 : ℝ) ≤ H' := le_trans h10 hH
  by_cases hbig : 1 ≤ |Λ|
  · have : H' ^ (-(10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH1 (by norm_num)
    linarith
  push_neg at hbig
  -- the full height is at most `3H'`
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
    have : 1 ≤ H' := hH1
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
  have hm := log23_explicit_RS20 hRS a b d hne
  have hc' : 0 ≤ cRS20 / 3 ^ (8.75 : ℝ) := (div_pos cRS20_pos (by positivity)).le
  have hm' : cRS20 / 3 ^ (8.75 : ℝ) / 3 ^ (8.75 : ℝ) / H' ^ (8.75 : ℝ) ≤ |Λ| :=
    (div_rpow_three_le hc' (by norm_num) (by linarith) hHpos hHH).trans hm
  have hc'' : 0 < cRS20 / 3 ^ (8.75 : ℝ) / 3 ^ (8.75 : ℝ) :=
    div_pos (div_pos cRS20_pos (by positivity)) (by positivity)
  refine rpow_neg_le_of_measure hc'' (by norm_num) hH1 hm' (le_trans ?_ hH)
  have h1 := inv_cRS20_rhin_le
  have hpos : 0 ≤ 1 / (cRS20 / 3 ^ (8.75 : ℝ) / 3 ^ (8.75 : ℝ)) := by positivity
  calc (1 / (cRS20 / 3 ^ (8.75 : ℝ) / 3 ^ (8.75 : ℝ))) ^ (1 / ((10 : ℝ) - 8.75))
      ≤ ((10 : ℝ) ^ 222) ^ (1 / ((10 : ℝ) - 8.75)) :=
        Real.rpow_le_rpow hpos h1 (by norm_num)
    _ = (10 : ℝ) ^ ((222 : ℝ) * (1 / ((10 : ℝ) - 8.75))) := by
        rw [show ((10 : ℝ) ^ 222) = (10 : ℝ) ^ ((222 : ℕ) : ℝ) by rw [Real.rpow_natCast],
          ← Real.rpow_mul (by norm_num)]
        norm_num
    _ ≤ (10 : ℝ) ^ (178 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = (10 : ℝ) ^ 178 := by
        rw [show (178 : ℝ) = ((178 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

set_option maxRecDepth 20000 in
/-- **Result, Rhin's convention: exponent `10` for every `H' = max(|b|,|d|) ≥ 2`**,
conditional only on Rosser–Schoenfeld.  Rhin 1987, Proposition (7), has `13.3`
(`rhinProp7_of_RS`). -/
theorem rhinHeight_measure_RS (hRS : RosserSchoenfeldPsi) : RhinHeightLog23Measure 10 := by
  intro a b d hH2
  by_cases hbig : (10 : ℝ) ^ 178 ≤ max |(b : ℝ)| |(d : ℝ)|
  · exact log23_large_rhin_RS hRS a b d hbig
  · exact log23_finite_range_rhin a b d hH2 (not_le.mp hbig).le

/-- Our exponent `10` implies Rhin's `13.3` (same convention). -/
theorem rhinProp7_of_RS (hRS : RosserSchoenfeldPsi) : RhinProp7 :=
  (rhinHeight_measure_RS hRS).mono (by norm_num)

end CollatzMoonshot.FrontA.TwoLog
