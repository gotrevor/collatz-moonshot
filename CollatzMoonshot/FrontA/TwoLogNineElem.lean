/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogNineMeasure
import CollatzMoonshot.FrontA.ChebyshevCert30030
import CollatzMoonshot.FrontA.TwoLogNineElemLattice

/-!
# Exponent `9` for every height `H ≥ 2`, with no hypothesis

The binding input of the unconditional exponent is the rate `g` of an unconditional
`lcm(1..N) ≤ e^(gN)`.  `ChebyshevCert30030.lcmUpto_le_1057` proves `g = 1.057` (constant `1`)
from a period-30030 Chebyshev-type certificate, against Chebyshev's `1.10667`
(`ChebyshevSmall`).  At that rate the seven-factor kernel has exponent `8.55`
(`sevenKernel_measure_1057`), constant `log(1/c) ≤ 23920` in Rhin's height
(`log_inv_cN7r_le`), so `H^(−9)` holds for `H ≥ 10^23150` (`log23_large_nine_elem`,
`log23_large_rhin_nine_elem`); one lattice step and `log23_range_nine` cover the rest
(`TwoLogNineElemLattice`).

Headlines: `allHeight_measure_nine`, `rhinHeight_measure_nine : UnconditionalRhinNine`,
`rhinImprovementNineRS_unconditional`.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

set_option maxRecDepth 20000

/-- **Seven-factor kernel at the certified elementary rate `1.057`: exponent `8.55`**, no
hypothesis.  Sharp exponent at these rational rates: `8.5466`. -/
theorem sevenKernel_measure_1057 (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * (1 * 1) * ((Real.exp 1.057 * (93 / 5)) ^ 2000) ^ (2 + 1) *
          (6 * (1 * 1)) ^ (8.55 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (8.55 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hl5 := log_five_gt
  have ha := log_500_109_ge
  have hg : (1.057 : ℝ) < Real.log (500 / 109) := by linarith [hl2.1, hl2.2, hl3.1, hl3.2]
  obtain ⟨hγa, hγb⟩ := sevenKernel_rate_ok 1.057 hg (by norm_num)
  refine kernel_measure sevenKernel 2000 (by norm_num)
    (fun t => (sevenKernel_map_real_natDegree t).le)
    (fun t => by rw [sevenKernel_map_real_natDegree]; simp only [sevenIndex]; omega)
    (fun t j => sevenKernel_content t j)
    1 1 (Real.exp 1.057) (109 / 500) (93 / 5) 8.55
    le_rfl le_rfl (by norm_num) hγa hγb (Real.exp_pos _)
    sevenKernel_rem₁ sevenKernel_rem₂ sevenKernel_cen sevenKernel_det
    (fun t => ChebyshevCert.lcmUpto_le_1057 _) ?_ p q r h
  exact sevenKernel_exponent_ok _ _ (by linarith [hl2.1, hl2.2, hl3.1, hl3.2]) (by norm_num)

/-- **An unconditional rate `g` for `lcm(1..N)`** (constant `1`). -/
def LcmRate (g : ℝ) : Prop := ∀ N : ℕ, (Nat.lcmUpto N : ℝ) ≤ 1 * Real.exp g ^ N

theorem lcmRate_1057 : LcmRate 1.057 := ChebyshevCert.lcmUpto_le_1057

theorem LcmRate.mono {g g' : ℝ} (h : LcmRate g) (hg : g ≤ g') : LcmRate g' := fun N =>
  (h N).trans (by
    rw [one_mul, one_mul]
    exact pow_le_pow_left₀ (Real.exp_pos g).le (Real.exp_le_exp.mpr hg) N)

theorem lcmRate_of_RS (hRS : RosserSchoenfeldPsi) : LcmRate 1.048 :=
  LcmRate.mono (fun N => lcmUpto_le_of_RS hRS N) (by norm_num)

/-- **The seven-factor kernel at any unconditional rate.**  `μ` must satisfy the certified-rate
inequality `g + log 18.6⁺ ≤ μ·(log(500/109)⁻ − g)`, i.e. `μ ≥ (g + 2.92371)/(1.52277 − g)`. -/
theorem sevenKernel_measure_of_rate (g μ : ℝ) (hr : LcmRate g) (hg0 : 0 ≤ g)
    (hg : g < Real.log (500 / 109))
    (hμ : g + (Real.log 2 + 2 * Real.log 3 + 1 / 30)
      ≤ μ * (3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 + (1 - 4360 / 4500) - g))
    (hμ0 : 0 ≤ μ) (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * (1 * 1) * ((Real.exp g * (93 / 5)) ^ 2000) ^ (2 + 1) * (6 * (1 * 1)) ^ μ)
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ μ
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  obtain ⟨hγa, hγb⟩ := sevenKernel_rate_ok g hg hg0
  refine kernel_measure sevenKernel 2000 (by norm_num)
    (fun t => (sevenKernel_map_real_natDegree t).le)
    (fun t => by rw [sevenKernel_map_real_natDegree]; simp only [sevenIndex]; omega)
    (fun t j => sevenKernel_content t j)
    1 1 (Real.exp g) (109 / 500) (93 / 5) μ
    le_rfl le_rfl (by norm_num) hγa hγb (Real.exp_pos _)
    sevenKernel_rem₁ sevenKernel_rem₂ sevenKernel_cen sevenKernel_det
    (fun t => hr _) ?_ p q r h
  exact sevenKernel_exponent_ok _ _ hμ hμ0

/-- **Open question: an *elementary* (hypothesis-free, Lean-checked) proof of `LcmRate 1.048`.**
The statement is true (Rosser–Schoenfeld 1962 give `ψ(x) < 1.03883x`, so `lcmRate_of_RS`); the
open question is a finite certificate.  Simple Chebyshev-type certificates (`ChebyshevCert`)
reach `1.05581` at period `30030`; the staircase certificates of `ChebyshevStair` reach `1.043`
(`ChebyshevStair2310b`), which is what `TwoLogEightHalf` uses. -/
def RefinedLcmRateNode : Prop := LcmRate 1.048

noncomputable def cN7 : ℝ :=
  1 / (2 * (1 * 1) * ((Real.exp 1.057 * (93 / 5)) ^ 2000) ^ (2 + 1) * (6 * (1 * 1)) ^ (8.55 : ℝ))

/-- The constant in Rhin's height. -/
noncomputable def cN7r : ℝ := cN7 / 3 ^ (8.55 : ℝ) / 3 ^ (8.55 : ℝ)

theorem cN7_pos : 0 < cN7 := by unfold cN7; positivity

theorem cN7r_pos : 0 < cN7r := by unfold cN7r; have := cN7_pos; positivity

theorem cN7r_le : cN7r ≤ cN7 / 3 ^ (8.55 : ℝ) := by
  unfold cN7r
  have h0 : 0 ≤ cN7 / 3 ^ (8.55 : ℝ) := by have := cN7_pos; positivity
  exact div_le_self h0 (Real.one_le_rpow (by norm_num) (by norm_num))

/-- `log(1/cN7r) ≤ 23920` (numerically `23915.8`). -/
theorem log_inv_cN7r_le : Real.log (1 / cN7r) ≤ 23920 := by
  have hP : 1 / cN7r = 2 * (Real.exp 1.057 * (93 / 5)) ^ 6000
      * (6 : ℝ) ^ (8.55 : ℝ) * (3 : ℝ) ^ (8.55 : ℝ) * (3 : ℝ) ^ (8.55 : ℝ) := by
    unfold cN7r cN7
    simp only [mul_one]
    have h6p : (0 : ℝ) < (6 : ℝ) ^ (8.55 : ℝ) := by positivity
    have h3p : (0 : ℝ) < (3 : ℝ) ^ (8.55 : ℝ) := by positivity
    have hGp : (0 : ℝ) < Real.exp 1.057 * (93 / 5) := by positivity
    generalize Real.exp 1.057 * (93 / 5) = G at hGp ⊢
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

/-- **Threshold:** `(1/cN7r)^(1/(9 − 8.55)) ≤ 10^23150`. -/
theorem cN7_threshold : (1 / cN7r) ^ (1 / ((9 : ℝ) - 8.55)) ≤ 10 ^ 23150 := by
  have hpos : 0 < 1 / cN7r := one_div_pos.mpr cN7r_pos
  have hl := log_inv_cN7r_le
  have hl2 := FirstCrossing.log_two_bounds
  have hl5 := log_five_gt
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.rpow_def_of_pos hpos,
    show (10 : ℝ) ^ 23150 = Real.exp (23150 * Real.log 10) by
      rw [show (23150 : ℝ) * Real.log 10 = Real.log ((10 : ℝ) ^ 23150) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]]
  apply Real.exp_le_exp.mpr
  rw [h10, show (1 : ℝ) / ((9 : ℝ) - 8.55) = 20 / 9 by norm_num]
  nlinarith [hl2.1, hl2.2]

/-- Explicit constant, full height, unconditional: `cN7r / H^8.55 ≤ |a + b log 2 + d log 3|`. -/
theorem log23_explicit_nine_elem (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cN7r / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (8.55 : ℝ)
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have h := log23_of_twoLog (by norm_num) cN7_pos.le sevenKernel_measure_1057 a b d hne
  refine le_trans ?_ h
  have hH := one_le_height hne
  exact div_le_div_of_nonneg_right cN7r_le (by positivity)

/-- **Large heights, unconditional:** `H^(−9) ≤ |a + b log 2 + d log 3|` for `H ≥ 10^23150`. -/
theorem log23_large_nine_elem (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hH : (10 : ℝ) ^ 23150 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(9 : ℝ))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  rpow_neg_le_of_measure cN7r_pos (by norm_num) (one_le_height hne)
    (log23_explicit_nine_elem a b d hne) (cN7_threshold.trans hH)

/-- **Large heights, Rhin's convention, unconditional:** exponent `9` for
`max(|b|,|d|) ≥ 10^23150`. -/
theorem log23_large_rhin_nine_elem (a b d : ℤ) (hH : (10 : ℝ) ^ 23150 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(9 : ℝ)) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H' := max |(b : ℝ)| |(d : ℝ)| with hH'
  set Λ := (a : ℝ) + b * Real.log 2 + d * Real.log 3 with hΛ
  have h10 : (1 : ℝ) ≤ 10 ^ 23150 := one_le_pow₀ (by norm_num)
  have hH1 : (1 : ℝ) ≤ H' := le_trans h10 hH
  have hthr := cN7_threshold.trans hH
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
  have hm := log23_of_twoLog (by norm_num) cN7_pos.le sevenKernel_measure_1057 a b d hne
  have hc' : 0 ≤ cN7 / 3 ^ (8.55 : ℝ) := (div_pos cN7_pos (by positivity)).le
  have hm' : cN7r / H' ^ (8.55 : ℝ) ≤ |Λ| :=
    (div_rpow_three_le hc' (by norm_num) (by linarith) hHpos hHH).trans hm
  exact rpow_neg_le_of_measure cN7r_pos (by norm_num) hH1 hm' hthr


/-! ### The headlines -/

/-- **Rhin's Proposition (7) with exponent `9`, unconditionally** (Rhin's height). -/
def UnconditionalRhinNine : Prop := RhinHeightLog23Measure 9

/-- **Exponent `9` for every height `H ≥ 2`, unconditionally** (full height
`H = max(|a|,|b|,|d|)`). -/
theorem allHeight_measure_nine : AllHeightLog23Measure 9 :=
  allHeight_of_split log23_large_nine_elem log23_range_nine_elem

/-- **Exponent `9` for every `H' = max(|b|,|d|) ≥ 2`, unconditionally** (Rhin's height;
Rhin 1987, Proposition (7), has `13.3`). -/
theorem rhinHeight_measure_nine : UnconditionalRhinNine :=
  rhinHeight_of_split log23_large_rhin_nine_elem log23_range_nine_elem_rhin

/-- The Rosser–Schoenfeld-conditional statement, now without using its hypothesis. -/
theorem rhinImprovementNineRS_unconditional : RhinImprovementNineRS := fun _ =>
  rhinHeight_measure_nine

end CollatzMoonshot.FrontA.TwoLog
