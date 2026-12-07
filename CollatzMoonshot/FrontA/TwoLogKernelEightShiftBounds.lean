/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelEightFamily

/-!
# Uniform bounds for the three shifted eighth-factor rows

The shifts cost at most the fixed factor 144 on both intervals. The common
index's three central coefficients all lie in the range of the existing
coefficient envelope. Neither shift changes the exponential rates.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real Polynomial Set

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
attribute [local irreducible] eightKernel

theorem e8ShiftPoly_integrand_base (i t : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ((e8ShiftPoly i t).map (Int.castRingHom ℝ)).eval x /
      x ^ (e8FamilyIndex t + 1) =
    144 * (x ^ i / x ^ 2) *
      (((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x /
        x ^ (2 * (t + 323) + 1)) := by
  have heval : ((e8ShiftPoly i t).map (Int.castRingHom ℝ)).eval x =
      144 * (x ^ i * ((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x) := by
    simp [e8ShiftPoly]
  have he : e8FamilyIndex t + 1 = (2 * (t + 323) + 1) + 2 := by
    simp only [e8FamilyIndex]
  rw [heval, he, pow_add]
  field_simp [hx] <;> ring

theorem e8ShiftPoly_integrand_le (i t : ℕ) (hi : i ≤ 2) {x : ℝ} (hx : 1 ≤ x) :
    |((e8ShiftPoly i t).map (Int.castRingHom ℝ)).eval x /
      x ^ (e8FamilyIndex t + 1)| ≤
    144 * |((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x /
      x ^ (2 * (t + 323) + 1)| := by
  have hx0 : 0 < x := by linarith
  have hratio : x ^ i / x ^ 2 ≤ 1 :=
    (div_le_one (pow_pos hx0 _)).mpr (pow_le_pow_right₀ hx hi)
  have hratio0 : 0 ≤ x ^ i / x ^ 2 := div_nonneg (pow_nonneg hx0.le _) (sq_nonneg _)
  rw [e8ShiftPoly_integrand_base i t hx0.ne', abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 144), abs_of_nonneg hratio0]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 144))
    (abs_nonneg (((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x /
      x ^ (2 * (t + 323) + 1)))

/-- All shifted remainder integrals obey the original certificate rate. -/
theorem e8ShiftPoly_rem_of_cert {A lo hi : ℚ} {l : List ℚ}
    (hcert : coverOK fs8 10000 A lo hi l = true)
    (hlo : (2 : ℝ) ≤ lo) (hhi : (hi : ℝ) ≤ 4) (hlh : (lo : ℝ) ≤ hi)
    (hlen : (hi : ℝ) - lo ≤ 1) (t i : ℕ) (hi2 : i ≤ 2) :
    |kInt (e8ShiftPoly i) e8FamilyIndex lo hi t| ≤
      (144 * e8remainderC) * (A : ℝ) ^ (2 * t) := by
  have hA : (0 : ℝ) ≤ A := by exact_mod_cast coverOK_A_nonneg hcert
  have hC : 0 ≤ (144 * e8remainderC) * (A : ℝ) ^ (2 * t) :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans e8remainderC_one))
      (pow_nonneg hA _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (lo : ℝ)) (b := hi) (C := (144 * e8remainderC) * (A : ℝ) ^ (2 * t))
    (f := fun x => ((e8ShiftPoly i t).map (Int.castRingHom ℝ)).eval x /
      x ^ (e8FamilyIndex t + 1)) (fun x hx => by
        rw [Set.uIoc_of_le hlh] at hx
        have hx2 : 2 ≤ x := hlo.trans hx.1.le
        have hb := eightKernel_pointwise_of_cert hcert hlo hhi t hx.1.le hx.2
        rw [Real.norm_eq_abs]
        exact (e8ShiftPoly_integrand_le i t hi2 (by linarith)).trans
          ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlh)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hlen hC).trans_eq (mul_one _))

theorem e8ShiftPoly_rem23 (t i : ℕ) (hi : i ≤ 2) :
    |kInt (e8ShiftPoly i) e8FamilyIndex 2 3 t| ≤
      (144 * e8remainderC) * (87/400 : ℝ) ^ (2 * t) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    e8ShiftPoly_rem_of_cert e8certRem23 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t i hi

theorem e8ShiftPoly_rem34 (t i : ℕ) (hi : i ≤ 2) :
    |kInt (e8ShiftPoly i) e8FamilyIndex 3 4 t| ≤
      (144 * e8remainderC) * (87/400 : ℝ) ^ (2 * t) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    e8ShiftPoly_rem_of_cert e8certRem34 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t i hi

theorem e8ShiftPoly_cen_le (t i : ℕ) (hi : i ≤ 2) :
    |kCen (e8ShiftPoly i) e8FamilyIndex t| ≤
      (144 * e8centralC) * (461/25 : ℝ) ^ (2 * t) := by
  have hk : 2 * t ≤ e8FamilyIndex t - i := by simp only [e8FamilyIndex]; omega
  have hc := eightKernel_coeff_ge t (e8FamilyIndex t - i) hk
  rw [kCen, e8ShiftPoly_central_coeff i t hi, Int.cast_mul, Int.cast_ofNat, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 144)]
  exact (mul_le_mul_of_nonneg_left hc (by norm_num)).trans_eq (by ring)

end CollatzMoonshot.FrontA.TwoLog
