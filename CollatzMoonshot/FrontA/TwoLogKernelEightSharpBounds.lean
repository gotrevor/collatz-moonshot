/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelEightShiftBounds

/-!
# Retaining the fixed denominator powers in the eighth-factor bounds

The remainder denominator retains `2^647`, and the central coefficient
estimate retains `(141/50)^646`. Both improve constants without changing
the rates or the common-index family.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real Polynomial Set

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
attribute [local irreducible] eightKernel

noncomputable def e8RemSharp : ℝ := e8remainderC / 2 ^ 647
noncomputable def e8CenSharp : ℝ := e8centralC / (141/50) ^ 646

section
attribute [local irreducible] e8remainderC e8centralC

theorem e8RemSharp_pos : 0 < e8RemSharp := by
  have hn : (0 : ℝ) < e8remainderC := lt_of_lt_of_le zero_lt_one e8remainderC_one
  unfold e8RemSharp
  apply div_pos hn
  positivity

theorem e8CenSharp_pos : 0 < e8CenSharp := by
  have hn : (0 : ℝ) < e8centralC := lt_of_lt_of_le zero_lt_one e8centralC_one
  unfold e8CenSharp
  apply div_pos hn
  positivity

end

attribute [local irreducible] e8RemSharp e8CenSharp

/-- Rational copies used only to certify the sizes of the fixed constants. -/
def e8RemSharpQ : ℚ :=
  (∏ i : Fin 8, (![1, 2, 2, 8, 9, 16, 4, 16] i : ℚ) ^ e8surplus i) ^ 2 / 2 ^ 647

def e8CentralValuesQ : Fin 8 → ℚ :=
  ![291/50, 241/50, 341/50, 261/10, 1417077/2500,
    1499139/2500, 121509/625, 1006053/2500]

def e8CenSharpQ : ℚ :=
  (∏ i : Fin 8, e8CentralValuesQ i ^ e8surplus i) ^ 2 / (141/50) ^ 646

theorem e8RemSharpQ_cast : (e8RemSharpQ : ℝ) = e8RemSharp := by
  unfold e8RemSharpQ e8RemSharp e8remainderC
  push_cast
  congr 2

theorem e8CenSharpQ_cast : (e8CenSharpQ : ℝ) = e8CenSharp := by
  unfold e8CenSharpQ e8CenSharp e8centralC
  push_cast
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  fin_cases i <;> norm_num [e8CentralValuesQ, e8values]

/-- Eight rational factors, with fixed integer exponents; no function enumeration. -/
theorem e8SharpConstants_cert :
    1 ≤ e8RemSharpQ ∧ e8RemSharpQ ≤ 2 ^ 495 ∧
      1 ≤ e8CenSharpQ ∧ e8CenSharpQ ≤ 2 ^ 2873 := by
  native_decide

theorem e8RemSharp_one : 1 ≤ e8RemSharp := by
  rw [← e8RemSharpQ_cast]
  exact_mod_cast e8SharpConstants_cert.1

theorem e8RemSharp_le : e8RemSharp ≤ (2 : ℝ) ^ 495 := by
  rw [← e8RemSharpQ_cast]
  exact_mod_cast e8SharpConstants_cert.2.1

theorem e8CenSharp_le : e8CenSharp ≤ (2 : ℝ) ^ 2873 := by
  rw [← e8CenSharpQ_cast]
  exact_mod_cast e8SharpConstants_cert.2.2.2

theorem e8CenSharp_one : 1 ≤ e8CenSharp := by
  rw [← e8CenSharpQ_cast]
  exact_mod_cast e8SharpConstants_cert.2.2.1

/-- The fixed 647 denominator powers survive the pointwise estimate. -/
theorem eightKernel_pointwise_sharp {A lo hi : ℚ} {l : List ℚ}
    (hcert : coverOK fs8 10000 A lo hi l = true)
    (hlo : (2 : ℝ) ≤ lo) (hhi : (hi : ℝ) ≤ 4)
    (t : ℕ) {x : ℝ} (hxlo : (lo : ℝ) ≤ x) (hxhi : x ≤ hi) :
    |((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x /
      x ^ (2 * (t + 323) + 1)| ≤ e8RemSharp * (A : ℝ) ^ (2 * t) := by
  have hx2 : 2 ≤ x := hlo.trans hxlo
  have hx0 : 0 < x := by linarith
  have hA : (0 : ℝ) ≤ A := by exact_mod_cast coverOK_A_nonneg hcert
  have hb := eightKernel_eval_le_of_cert t x ((A : ℝ) * x) e8intervalBounds
    e8intervalBounds_one (e8values_le_intervalBounds ⟨hx2, hxhi.trans hhi⟩)
    (mul_nonneg hA hx0.le) (coverOK_sound l lo hi hcert x hxlo hxhi)
  have he : 2 * (t + 323) + 1 = 2 * t + 647 := by omega
  rw [abs_div, abs_of_pos (pow_pos hx0 _)]
  calc _ ≤ (e8remainderC * ((A : ℝ) * x) ^ (2 * t)) /
        x ^ (2 * (t + 323) + 1) :=
          div_le_div_of_nonneg_right hb (pow_nonneg hx0.le _)
    _ = (e8remainderC / x ^ 647) * (A : ℝ) ^ (2 * t) := by
      rw [he, pow_add, mul_pow]
      field_simp [hx0.ne'] <;> ring
    _ ≤ e8RemSharp * (A : ℝ) ^ (2 * t) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hA _)
      have hn : (0 : ℝ) ≤ e8remainderC := zero_le_one.trans e8remainderC_one
      unfold e8RemSharp
      apply div_le_div_of_nonneg_left hn
      · positivity
      · exact pow_le_pow_left₀ (by norm_num) hx2 647

theorem e8ShiftPoly_rem_sharp_of_cert {A lo hi : ℚ} {l : List ℚ}
    (hcert : coverOK fs8 10000 A lo hi l = true)
    (hlo : (2 : ℝ) ≤ lo) (hhi : (hi : ℝ) ≤ 4) (hlh : (lo : ℝ) ≤ hi)
    (hlen : (hi : ℝ) - lo ≤ 1) (t i : ℕ) (hi2 : i ≤ 2) :
    |kInt (e8ShiftPoly i) e8FamilyIndex lo hi t| ≤
      (144 * e8RemSharp) * (A : ℝ) ^ (2 * t) := by
  have hA : (0 : ℝ) ≤ A := by exact_mod_cast coverOK_A_nonneg hcert
  have hC : 0 ≤ (144 * e8RemSharp) * (A : ℝ) ^ (2 * t) :=
    mul_nonneg (mul_nonneg (by norm_num) e8RemSharp_pos.le) (pow_nonneg hA _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (lo : ℝ)) (b := hi) (C := (144 * e8RemSharp) * (A : ℝ) ^ (2 * t))
    (f := fun x => ((e8ShiftPoly i t).map (Int.castRingHom ℝ)).eval x /
      x ^ (e8FamilyIndex t + 1)) (fun x hx => by
        rw [Set.uIoc_of_le hlh] at hx
        have hx2 : 2 ≤ x := hlo.trans hx.1.le
        have hb := eightKernel_pointwise_sharp hcert hlo hhi t hx.1.le hx.2
        rw [Real.norm_eq_abs]
        exact (e8ShiftPoly_integrand_le i t hi2 (by linarith)).trans
          ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlh)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hlen hC).trans_eq (mul_one _))

theorem e8ShiftPoly_rem23_sharp (t i : ℕ) (hi : i ≤ 2) :
    |kInt (e8ShiftPoly i) e8FamilyIndex 2 3 t| ≤
      (144 * e8RemSharp) * (87/400 : ℝ) ^ (2 * t) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    e8ShiftPoly_rem_sharp_of_cert e8certRem23 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t i hi

theorem e8ShiftPoly_rem34_sharp (t i : ℕ) (hi : i ≤ 2) :
    |kInt (e8ShiftPoly i) e8FamilyIndex 3 4 t| ≤
      (144 * e8RemSharp) * (87/400 : ℝ) ^ (2 * t) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    e8ShiftPoly_rem_sharp_of_cert e8certRem34 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t i hi

/-- Every central position retains at least 646 powers of the evaluation radius. -/
theorem e8ShiftPoly_cen_sharp (t i : ℕ) (hi : i ≤ 2) :
    |kCen (e8ShiftPoly i) e8FamilyIndex t| ≤
      (144 * e8CenSharp) * (461/25 : ℝ) ^ (2 * t) := by
  have hk : 2 * t + 646 ≤ e8FamilyIndex t - i := by simp only [e8FamilyIndex]; omega
  have hc := eightKernel_coeff_weighted t (e8FamilyIndex t - i)
  have hm := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 141/50) hk)
    (abs_nonneg ((eightKernel (t + 323)).coeff (e8FamilyIndex t - i) : ℝ))
  have hb : |((eightKernel (t + 323)).coeff (e8FamilyIndex t - i) : ℝ)| ≤
      e8CenSharp * (461/25 : ℝ) ^ (2 * t) := by
    apply (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (141/50) ^ (2*t+646))).mp
    calc _ ≤ e8centralC * ((461/25 : ℝ) * (141/50)) ^ (2 * t) := hm.trans hc
      _ = _ := by unfold e8CenSharp; rw [pow_add, mul_pow]; field_simp <;> ring
  rw [kCen, e8ShiftPoly_central_coeff i t hi, Int.cast_mul, Int.cast_ofNat, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 144)]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)

end CollatzMoonshot.FrontA.TwoLog
