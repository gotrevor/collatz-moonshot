/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelEightCert

/-!
# Certified uniform bounds for every rounded eighth-factor kernel

The remainder rate is `87/400 = 0.2175`, and the coefficient rate is
`461/25 = 18.44`. The fixed shift by 323 is absorbed in explicit constants;
the subsequent index still runs through every natural number. Coefficient
bounds include odd indices, as required for the three same-index shifts.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real Polynomial

set_option maxRecDepth 4096

/-- Alternating coefficients allow an absolute coefficient bound at every
index, including the odd central coefficient of the middle shifted row. -/
theorem abs_coeff_mul_pow_le_eval_neg {p : ℤ[X]} (hp : AltNonneg p)
    {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    |(p.coeff k : ℝ)| * ρ ^ k ≤ (p.map (Int.castRingHom ℝ)).eval (-ρ) := by
  have hterm (j : ℕ) : 0 ≤ (p.map (Int.castRingHom ℝ)).coeff j * (-ρ) ^ j := by
    rw [Polynomial.coeff_map, eq_intCast, neg_pow]
    have h' : (0 : ℝ) ≤ (((-1 : ℤ) ^ j * p.coeff j : ℤ) : ℝ) := by
      exact_mod_cast hp j
    push_cast at h'
    have he : (p.coeff j : ℝ) * ((-1) ^ j * ρ ^ j) =
        ((-1) ^ j * (p.coeff j : ℝ)) * ρ ^ j := by ring
    rw [he]
    exact mul_nonneg h' (pow_nonneg hρ.le _)
  have heq : (p.map (Int.castRingHom ℝ)).coeff k * (-ρ) ^ k =
      |(p.coeff k : ℝ)| * ρ ^ k := by
    conv_lhs => rw [← abs_of_nonneg (hterm k)]
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos hρ, Polynomial.coeff_map, eq_intCast]
  rw [Polynomial.eval_eq_sum_range]
  by_cases hk : k < (p.map (Int.castRingHom ℝ)).natDegree + 1
  · rw [← heq]
    exact Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_range.mpr hk)
  · have hzero : p.coeff k = 0 := by
      have h := Polynomial.coeff_eq_zero_of_natDegree_lt
        (p := p.map (Int.castRingHom ℝ)) (n := k) (by omega)
      simpa using h
    rw [hzero]
    simpa using Finset.sum_nonneg (fun j _ => hterm j)

theorem eightKernel_rem23 (t : ℕ) :
    |kInt eightKernel (fun n => 2 * n) 2 3 (t + 323)| ≤
      e8remainderC * (87/400 : ℝ) ^ (2 * t) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    eightKernel_rem_of_cert e8certRem23 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t

theorem eightKernel_rem34 (t : ℕ) :
    |kInt eightKernel (fun n => 2 * n) 3 4 (t + 323)| ≤
      e8remainderC * (87/400 : ℝ) ^ (2 * t) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    eightKernel_rem_of_cert e8certRem34 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t

/-- Explicit coefficient loss from rounding, before the useful power of
`141/50` in the coefficient estimate is cancelled. -/
noncomputable def e8centralC : ℝ :=
  (∏ i, e8values (-(141/50)) i ^ e8surplus i) ^ 2

theorem e8central_values_one (i : Fin 8) : 1 ≤ e8values (-(141/50)) i := by
  fin_cases i <;> norm_num [e8values]

theorem e8centralC_one : 1 ≤ e8centralC := by
  apply one_le_pow₀
  exact Finset.one_le_prod₀ (fun i _ => one_le_pow₀ (e8central_values_one i))

/-- The certified evaluation at a negative rational controls all central
coefficients of the rounded family, uniformly in the index. -/
theorem eightKernel_coeff_weighted (t k : ℕ) :
    |((eightKernel (t + 323)).coeff k : ℝ)| * (141/50 : ℝ) ^ k ≤
      e8centralC * ((461/25 : ℝ) * (141/50)) ^ (2 * t) := by
  have hcert : prodR fs8 (-(141/50)) ≤ ((461/25 : ℝ) * (141/50)) ^ 10000 := by
    have h := prodR_le_prodBnd fs8 (-(141/50)) 0 (x := -(141/50)) (by norm_num)
    have hc : (prodBnd fs8 (-(141/50)) 0 : ℝ) ≤
        ((((461/25 : ℚ) * (141/50)) ^ 10000 : ℚ) : ℝ) := Rat.cast_le.mpr e8certCen
    simp only [Rat.cast_pow, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] at hc
    exact h.trans hc
  have he := eightKernel_eval_le_of_cert t (-(141/50)) ((461/25 : ℝ) * (141/50))
    (e8values (-(141/50))) e8central_values_one (fun _ => le_rfl) (by norm_num) hcert
  exact (abs_coeff_mul_pow_le_eval_neg (eightKernel_altNonneg _) (by norm_num) k).trans
    ((le_abs_self _).trans he)

/-- A uniform bound covering all three central coefficients of the proposed
shifted family: each index is at least `2t`. -/
theorem eightKernel_coeff_ge (t k : ℕ) (hk : 2 * t ≤ k) :
    |((eightKernel (t + 323)).coeff k : ℝ)| ≤ e8centralC * (461/25 : ℝ) ^ (2 * t) := by
  have h := eightKernel_coeff_weighted t k
  have hm := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 141/50) hk)
    (abs_nonneg ((eightKernel (t + 323)).coeff k : ℝ))
  have he : e8centralC * ((461/25 : ℝ) * (141/50)) ^ (2 * t) =
      (e8centralC * (461/25 : ℝ) ^ (2 * t)) * (141/50 : ℝ) ^ (2 * t) := by
    rw [mul_pow]; ring
  rw [he] at h
  exact (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (141/50 : ℝ) ^ (2 * t))).mp
    (hm.trans h)

end CollatzMoonshot.FrontA.TwoLog
