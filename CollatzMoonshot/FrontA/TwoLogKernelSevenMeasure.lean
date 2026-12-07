/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelSevenDet

/-!
# The seven-factor kernel's explicit measure (assembly)

Feeds the leaves of `TwoLogKernelSevenCert` (remainders, central coefficient) and
`TwoLogKernelSevenDet` (non-degeneracy) into the generic `kernel_measure`, with the denominator
bound from Trudgian's explicit PNT (`TwoLogPNT`).
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

/-! ### Assembly: exponent `7.55` under Trudgian's explicit PNT -/

/-- `log 18.6 ≤ log 18 + 1/30`. -/
theorem log_93_5_le : Real.log (93 / 5) ≤ Real.log 2 + 2 * Real.log 3 + 1 / 30 := by
  have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring
  have h : Real.log (93 / 5) = Real.log 18 + Real.log (93 / 90) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.log (93 / 90) ≤ 93 / 90 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [h, h18]; linarith

/-- `log(500/109) ≥ log(40/9) + 1 − 4360/4500`. -/
theorem log_500_109_ge :
    3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 + (1 - 4360 / 4500)
      ≤ Real.log (500 / 109) := by
  have h409 : Real.log (40 / 9) = 3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (40 : ℝ) = 2 ^ (3 : ℕ) * 5 by norm_num, show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have h : Real.log (500 / 109) = Real.log (40 / 9) + Real.log (4500 / 4360) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 : 1 - (4500 / 4360 : ℝ)⁻¹ ≤ Real.log (4500 / 4360) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [h, ← h409]
  have : (4500 / 4360 : ℝ)⁻¹ = 4360 / 4500 := by norm_num
  rw [this] at h2
  linarith

/-- **The seven-factor kernel gives exponent `7.55` with an explicit constant**, conditional on
Trudgian's explicit PNT (`TrudgianPsi`) and the open non-degeneracy leaf `sevenKernel_det`.
Exponent at these rational rates: `(log 18.6 + 1.00037)/(log(500/109) − 1.00037) = 7.504`
(`7.512` after the elementary log bounds); `7.55` is taken for margin.  Below Rhin's `7.616`. -/
theorem sevenKernel_measure_trudgian (hT : TrudgianPsi) (p q r : ℤ)
    (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * (trudgianC₁ * 1) * ((Real.exp 1.00037 * (93 / 5)) ^ 2000) ^ (2 + 1) *
          (6 * (trudgianC₁ * 1)) ^ (7.55 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (7.55 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hl5 := log_five_gt
  have hb := log_93_5_le
  have ha := log_500_109_ge
  have hγ : 0 < Real.exp 1.00037 := Real.exp_pos _
  have e1 : Real.log (Real.exp 1.00037 * (93 / 5)) = 1.00037 + Real.log (93 / 5) := by
    rw [Real.log_mul hγ.ne' (by norm_num : (93 / 5 : ℝ) ≠ 0), Real.log_exp]
  have e2 : Real.log (Real.exp 1.00037 * (109 / 500))
      = 1.00037 - Real.log (500 / 109) := by
    rw [Real.log_mul hγ.ne' (by norm_num : (109 / 500 : ℝ) ≠ 0), Real.log_exp,
      show (109 / 500 : ℝ) = (500 / 109)⁻¹ by norm_num, Real.log_inv]; ring
  have hγa : Real.exp 1.00037 * (109 / 500) < 1 := by
    have hpos : 0 < Real.exp 1.00037 * (109 / 500) := by positivity
    rw [← Real.log_neg_iff hpos, e2]
    linarith [hl2.1, hl2.2, hl3.1, hl3.2]
  have hγb : 1 ≤ Real.exp 1.00037 * (93 / 5) := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 1.00037 by norm_num); nlinarith
  have hC₁ : 1 ≤ trudgianC₁ := by unfold trudgianC₁; exact Real.one_le_exp (by positivity)
  refine kernel_measure sevenKernel 2000 (by norm_num)
    (fun t => (sevenKernel_map_real_natDegree t).le)
    (fun t => by rw [sevenKernel_map_real_natDegree]; simp only [sevenIndex]; omega)
    (fun t j => sevenKernel_content t j)
    trudgianC₁ 1 (Real.exp 1.00037) (109 / 500) (93 / 5) 7.55
    hC₁ le_rfl (by norm_num) hγa hγb hγ
    sevenKernel_rem₁ sevenKernel_rem₂ sevenKernel_cen sevenKernel_det
    (fun t => lcmUpto_le_of_trudgian hT _) ?_ p q r h
  rw [e1, one_div, Real.log_inv, e2]
  linarith [hl2.1, hl2.2, hl3.1, hl3.2]

/-- **The seven-factor kernel has exponent `7.55`**, conditional on Trudgian. -/
theorem sevenKernel_effectiveMeasure (hT : TrudgianPsi) : EffectiveTwoLogMeasure 7.55 :=
  ⟨_, by unfold trudgianC₁; positivity, sevenKernel_measure_trudgian hT⟩

/-- … hence `EffectiveRhinExponent` (`7.616`), conditional on the same. -/
theorem effectiveRhinExponent_of_sevenKernel (hT : TrudgianPsi) : EffectiveRhinExponent :=
  (sevenKernel_effectiveMeasure hT).mono (by norm_num)


/-! ### The same kernel with the unconditional and Rosser–Schoenfeld denominator bounds -/

/-- Exponent inequality for the seven-factor kernel at denominator rate `γ = e^g`. -/
theorem sevenKernel_exponent_ok (g μ : ℝ)
    (hμ : g + (Real.log 2 + 2 * Real.log 3 + 1 / 30)
      ≤ μ * (3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 + (1 - 4360 / 4500) - g))
    (hμ0 : 0 ≤ μ) :
    Real.log (Real.exp g * (93 / 5)) ≤ μ * Real.log (1 / (Real.exp g * (109 / 500))) := by
  have hb := log_93_5_le
  have ha := log_500_109_ge
  have e1 : Real.log (Real.exp g * (93 / 5)) = g + Real.log (93 / 5) := by
    rw [Real.log_mul (Real.exp_pos g).ne' (by norm_num : (93 / 5 : ℝ) ≠ 0), Real.log_exp]
  have e2 : Real.log (Real.exp g * (109 / 500)) = g - Real.log (500 / 109) := by
    rw [Real.log_mul (Real.exp_pos g).ne' (by norm_num : (109 / 500 : ℝ) ≠ 0), Real.log_exp,
      show (109 / 500 : ℝ) = (500 / 109)⁻¹ by norm_num, Real.log_inv]; ring
  rw [e1, one_div, Real.log_inv, e2]
  nlinarith [mul_le_mul_of_nonneg_left ha hμ0]

theorem sevenKernel_rate_ok (g : ℝ) (hg : g < Real.log (500 / 109)) (hg0 : 0 ≤ g) :
    Real.exp g * (109 / 500) < 1 ∧ 1 ≤ Real.exp g * (93 / 5) := by
  constructor
  · have hpos : 0 < Real.exp g * (109 / 500) := by positivity
    rw [← Real.log_neg_iff hpos, Real.log_mul (Real.exp_pos g).ne' (by norm_num), Real.log_exp,
      show (109 / 500 : ℝ) = (500 / 109)⁻¹ by norm_num, Real.log_inv]
    linarith
  · have := Real.one_le_exp hg0; nlinarith

/-- **Unconditional: exponent `9.72`** from the seven-factor kernel and the Chebyshev 1852 bound
`lcmUpto N ≤ e^330034·e^((33.2/30)N)` (improves `effectiveTwoLogMeasure_elementary`, `10.39`).
Sharp exponent at these rational rates: `9.672`. -/
theorem sevenKernel_measure_elementary (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * (Real.exp 330034 * 1) * ((Real.exp (33.2 / 30) * (93 / 5)) ^ 2000) ^ (2 + 1) *
          (6 * (Real.exp 330034 * 1)) ^ (9.72 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (9.72 : ℝ)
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
    (Real.exp 330034) 1 (Real.exp (33.2 / 30)) (109 / 500) (93 / 5) 9.72
    (Real.one_le_exp (by norm_num)) le_rfl (by norm_num) hγa hγb (Real.exp_pos _)
    sevenKernel_rem₁ sevenKernel_rem₂ sevenKernel_cen sevenKernel_det
    (fun t => ChebyshevElem.lcmUpto_le_elementary _) ?_ p q r h
  exact sevenKernel_exponent_ok _ _ (by linarith [hl2.1, hl2.2, hl3.1, hl3.2]) (by norm_num)

/-- **Unconditional exponent `9.72`.** -/
theorem sevenKernel_effectiveMeasure_elementary : EffectiveTwoLogMeasure 9.72 :=
  ⟨_, by positivity, sevenKernel_measure_elementary⟩

/-- **Under Rosser–Schoenfeld (`ψ(x) ≤ 1.03883x`): exponent `8.21`** (improves
`effectiveTwoLogMeasure_of_RS`, `8.68`).  Sharp at these rates: `8.188`. -/
theorem sevenKernel_measure_RS (hRS : RosserSchoenfeldPsi) (p q r : ℤ)
    (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * (1 * 1) * ((Real.exp 1.03883 * (93 / 5)) ^ 2000) ^ (2 + 1) *
          (6 * (1 * 1)) ^ (8.21 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (8.21 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hl2 := FirstCrossing.log_two_bounds
  have hl3 := FirstCrossing.log_three_bounds
  have hl5 := log_five_gt
  have ha := log_500_109_ge
  have hg : (1.03883 : ℝ) < Real.log (500 / 109) := by linarith [hl2.1, hl2.2, hl3.1, hl3.2]
  obtain ⟨hγa, hγb⟩ := sevenKernel_rate_ok 1.03883 hg (by norm_num)
  refine kernel_measure sevenKernel 2000 (by norm_num)
    (fun t => (sevenKernel_map_real_natDegree t).le)
    (fun t => by rw [sevenKernel_map_real_natDegree]; simp only [sevenIndex]; omega)
    (fun t j => sevenKernel_content t j)
    1 1 (Real.exp 1.03883) (109 / 500) (93 / 5) 8.21
    le_rfl le_rfl (by norm_num) hγa hγb (Real.exp_pos _)
    sevenKernel_rem₁ sevenKernel_rem₂ sevenKernel_cen sevenKernel_det
    (fun t => lcmUpto_le_of_RS hRS _) ?_ p q r h
  exact sevenKernel_exponent_ok _ _ (by linarith [hl2.1, hl2.2, hl3.1, hl3.2]) (by norm_num)

/-- **Exponent `8.21` under Rosser–Schoenfeld.** -/
theorem sevenKernel_effectiveMeasure_RS (hRS : RosserSchoenfeldPsi) :
    EffectiveTwoLogMeasure 8.21 :=
  ⟨_, by positivity, sevenKernel_measure_RS hRS⟩

end CollatzMoonshot.FrontA.TwoLog
