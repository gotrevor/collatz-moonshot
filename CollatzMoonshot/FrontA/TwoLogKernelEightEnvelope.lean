/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelEight

/-!
# Uniform envelopes for the rounded eight-factor kernel

At index `t + 323`, every scaled rounded weight contains its ideal weight at
index `t`, with a bounded nonnegative surplus. Extracting this surplus uses
only multiplication and natural powers, so the comparison remains valid at
the roots of all eight factors. A single fixed-weight partition certificate
therefore bounds every index, with an explicit constant.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real Polynomial
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Ideal weights, with denominator 10000. -/
def e8ideal : Fin 8 → ℕ := ![6984, 5139, 4538, 1435, 309, 320, 292, 31]

/-- Actual integer weights at index `n`. -/
def e8weights (n : ℕ) : Fin 8 → ℕ :=
  ![e8w1 n, e8w2 n, e8w3 n, e8w4 n, e8w5 n, e8w6 n, e8w7 n, e8w8 n]

/-- Integer upper bounds for the surplus after the shift by 323. -/
def e8surplus : Fin 8 → ℕ := ![233, 166, 160, 47, 10, 11, 10, 2]

private theorem e8scaled_bounds_aux (t v1 v2 v3 v4 v5 v6 v7 v8 : ℕ)
    (h1 : (v1 : ℤ) + v4 + 2 * v5 + 2 * v6 + v7 + v8 = t + 323)
    (h2 : (v2 : ℤ) = 2 * v4 + 3 * v5 + 4 * v6 + 2 * v8)
    (h3 : (v3 : ℤ) + (2 * v4 + 3 * v5 + 4 * v6 + v7 + 3 * v8) = t + 323)
    (h4 : 10000 * (v4 : ℤ) ≤ 1435 * (t + 323) ∧ 1435 * (t + 323) < 10000 * (v4 : ℤ) + 10000)
    (h5 : 10000 * (v5 : ℤ) ≤ 309 * (t + 323) ∧ 309 * (t + 323) < 10000 * (v5 : ℤ) + 10000)
    (h6 : 10000 * (v6 : ℤ) ≤ 320 * (t + 323) ∧ 320 * (t + 323) < 10000 * (v6 : ℤ) + 10000)
    (h7 : 10000 * (v7 : ℤ) ≤ 292 * (t + 323) ∧ 292 * (t + 323) < 10000 * (v7 : ℤ) + 10000)
    (h8 : 10000 * (v8 : ℤ) ≤ 31 * (t + 323) ∧ 31 * (t + 323) < 10000 * (v8 : ℤ) + 10000)
    (i : Fin 8) :
    (e8ideal i : ℤ) * t ≤ 10000 * ((![v1,v2,v3,v4,v5,v6,v7,v8] i : ℕ) : ℤ) ∧
    10000 * ((![v1,v2,v3,v4,v5,v6,v7,v8] i : ℕ) : ℤ) ≤ (e8ideal i : ℤ) * t + 10000 * (e8surplus i : ℤ) := by
  fin_cases i
  · change 6984 * (t : ℤ) ≤ 10000 * (v1 : ℤ) ∧ 10000 * (v1 : ℤ) ≤ 6984 * t + 10000 * 233
    constructor
    · linear_combination -10000 * h1 + h4.1 + 2 * h5.1 + 2 * h6.1 + h7.1 + h8.1
    · linear_combination 10000 * h1 + h4.2 + 2 * h5.2 + 2 * h6.2 + h7.2 + h8.2
  · change 5139 * (t : ℤ) ≤ 10000 * (v2 : ℤ) ∧ 10000 * (v2 : ℤ) ≤ 5139 * t + 10000 * 166
    constructor
    · linear_combination -10000 * h2 + 2 * h4.2 + 3 * h5.2 + 4 * h6.2 + 2 * h8.2
    · linear_combination 10000 * h2 + 2 * h4.1 + 3 * h5.1 + 4 * h6.1 + 2 * h8.1
  · change 4538 * (t : ℤ) ≤ 10000 * (v3 : ℤ) ∧ 10000 * (v3 : ℤ) ≤ 4538 * t + 10000 * 160
    constructor
    · linear_combination -10000 * h3 + 2 * h4.1 + 3 * h5.1 + 4 * h6.1 + h7.1 + 3 * h8.1
    · linear_combination 10000 * h3 + 2 * h4.2 + 3 * h5.2 + 4 * h6.2 + h7.2 + 3 * h8.2
  · change 1435 * (t : ℤ) ≤ 10000 * (v4 : ℤ) ∧ 10000 * (v4 : ℤ) ≤ 1435 * t + 10000 * 47
    constructor
    · linear_combination h4.2
    · linear_combination h4.1
  · change 309 * (t : ℤ) ≤ 10000 * (v5 : ℤ) ∧ 10000 * (v5 : ℤ) ≤ 309 * t + 10000 * 10
    constructor
    · linear_combination h5.2
    · linear_combination h5.1
  · change 320 * (t : ℤ) ≤ 10000 * (v6 : ℤ) ∧ 10000 * (v6 : ℤ) ≤ 320 * t + 10000 * 11
    constructor
    · linear_combination h6.2
    · linear_combination h6.1
  · change 292 * (t : ℤ) ≤ 10000 * (v7 : ℤ) ∧ 10000 * (v7 : ℤ) ≤ 292 * t + 10000 * 10
    constructor
    · linear_combination h7.2
    · linear_combination h7.1
  · change 31 * (t : ℤ) ≤ 10000 * (v8 : ℤ) ∧ 10000 * (v8 : ℤ) ≤ 31 * t + 10000 * 2
    constructor
    · linear_combination h8.2
    · linear_combination h8.1



/-- All eight rounded exponents admit a root-safe extraction of the ideal
kernel. This is uniform in `t`, with no residue-class enumeration. -/
theorem e8weights_scaled_bounds (t : ℕ) (i : Fin 8) :
    (e8ideal i : ℤ) * t ≤ 10000 * (e8weights (t + 323) i : ℤ) ∧
    10000 * (e8weights (t + 323) i : ℤ) ≤ (e8ideal i : ℤ) * t + 10000 * (e8surplus i : ℤ) := by
  have hd (k : ℕ) :
      10000 * (k * (t + 323) / 10000) ≤ k * (t + 323) ∧
      k * (t + 323) < 10000 * (k * (t + 323) / 10000) + 10000 := by
    constructor
    · simpa only [Nat.mul_comm 10000] using Nat.div_mul_le_self (k * (t + 323)) 10000
    · calc k * (t + 323) = 10000 * (k * (t + 323) / 10000) + k * (t + 323) % 10000 :=
            (Nat.div_add_mod _ _).symm
        _ < _ := Nat.add_lt_add_left (Nat.mod_lt _ (by norm_num)) _
  have h4 := hd 1435
  have h5 := hd 309
  have h6 := hd 320
  have h7 := hd 292
  have h8 := hd 31
  change 10000 * e8w4 (t + 323) ≤ _ ∧ _ < 10000 * e8w4 (t + 323) + 10000 at h4
  change 10000 * e8w5 (t + 323) ≤ _ ∧ _ < 10000 * e8w5 (t + 323) + 10000 at h5
  change 10000 * e8w6 (t + 323) ≤ _ ∧ _ < 10000 * e8w6 (t + 323) + 10000 at h6
  change 10000 * e8w7 (t + 323) ≤ _ ∧ _ < 10000 * e8w7 (t + 323) + 10000 at h7
  change 10000 * e8w8 (t + 323) ≤ _ ∧ _ < 10000 * e8w8 (t + 323) + 10000 at h8
  have h1 := (e8weight_balance (t + 323)).2.2
  have h2 : e8w2 (t + 323) = 2 * e8w4 (t + 323) + 3 * e8w5 (t + 323) +
      4 * e8w6 (t + 323) + 2 * e8w8 (t + 323) := rfl
  have h3 : e8w3 (t + 323) + (2 * e8w4 (t + 323) + 3 * e8w5 (t + 323) +
      4 * e8w6 (t + 323) + e8w7 (t + 323) + 3 * e8w8 (t + 323)) = t + 323 :=
    Nat.sub_add_cancel (e8weight_feasible (t + 323)).2
  simp only [e8weights]
  apply e8scaled_bounds_aux t _ _ _ _ _ _ _ _
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4
  · exact_mod_cast h5
  · exact_mod_cast h6
  · exact_mod_cast h7
  · exact_mod_cast h8


/-- Bounded surplus in a power, without dividing by its base. -/
theorem pow_le_of_exponent_surplus (z M : ℝ) (w a d D t : ℕ)
    (hz : 0 ≤ z) (hzM : z ≤ M) (hM : 1 ≤ M)
    (hlo : a * t ≤ D * w) (hhi : D * w ≤ a * t + D * d) :
    (z ^ w) ^ D ≤ (z ^ a) ^ t * (M ^ d) ^ D := by
  have he : D * w = a * t + (D * w - a * t) := by omega
  have hs : D * w - a * t ≤ D * d := by omega
  calc (z ^ w) ^ D = z ^ (D * w) := by rw [← pow_mul, Nat.mul_comm w D]
    _ = z ^ (a * t) * z ^ (D * w - a * t) := by
      conv_lhs => rw [he, pow_add]
    _ ≤ z ^ (a * t) * M ^ (D * d) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
      exact (pow_le_pow_left₀ hz hzM _).trans (pow_le_pow_right₀ hM hs)
    _ = (z ^ a) ^ t * (M ^ d) ^ D := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm D d]

/-- A fixed weighted-product envelope transfers to arbitrary rounded weights
with bounded surplus. Zero factors are allowed. -/
theorem prod_pow_le_of_scaled_bounds {ι : Type*} [Fintype ι]
    (z M : ι → ℝ) (w a d : ι → ℕ) (D t : ℕ) (R : ℝ)
    (hD : D ≠ 0) (hz : ∀ i, 0 ≤ z i) (hzM : ∀ i, z i ≤ M i)
    (hM : ∀ i, 1 ≤ M i) (hR : 0 ≤ R)
    (hw : ∀ i, (a i : ℤ) * t ≤ (D : ℤ) * w i ∧
      (D : ℤ) * w i ≤ (a i : ℤ) * t + (D : ℤ) * d i)
    (hcert : (∏ i, z i ^ a i) ≤ R ^ D) :
    (∏ i, z i ^ w i) ≤ (∏ i, M i ^ d i) * R ^ t := by
  have hM0 : ∀ i, 0 ≤ M i := fun i => zero_le_one.trans (hM i)
  have hpM : 0 ≤ ∏ i, M i ^ d i := Finset.prod_nonneg (fun i _ => pow_nonneg (hM0 i) _)
  have hpz : 0 ≤ ∏ i, z i ^ a i := Finset.prod_nonneg (fun i _ => pow_nonneg (hz i) _)
  apply le_of_pow_le_pow_left₀ hD (mul_nonneg hpM (pow_nonneg hR _))
  calc (∏ i, z i ^ w i) ^ D
      = ∏ i, (z i ^ w i) ^ D := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ i, ((z i ^ a i) ^ t * (M i ^ d i) ^ D) := by
      apply Finset.prod_le_prod₀
      · intro i _; exact pow_nonneg (pow_nonneg (hz i) _) _
      · intro i _
        exact pow_le_of_exponent_surplus _ _ _ _ _ _ _ (hz i) (hzM i) (hM i)
          (by exact_mod_cast (hw i).1) (by exact_mod_cast (hw i).2)
    _ = (∏ i, z i ^ a i) ^ t * (∏ i, M i ^ d i) ^ D := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]
    _ ≤ (R ^ D) ^ t * (∏ i, M i ^ d i) ^ D := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpz hcert _) (pow_nonneg hpM _)
    _ = ((∏ i, M i ^ d i) * R ^ t) ^ D := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm D t, mul_comm]

/-- Absolute values of the eight factors. -/
noncomputable def e8values (x : ℝ) : Fin 8 → ℝ :=
  ![|x - 3|, |x - 2|, |x - 4|, |5 * x - 12|,
    |17 * x ^ 2 - 102 * x + 144|, |19 * x ^ 2 - 108 * x + 144|,
    |6 * x ^ 2 - 35 * x + 48|, |13 * x ^ 2 - 72 * x + 96|]

theorem e8values_nonneg (x : ℝ) (i : Fin 8) : 0 ≤ e8values x i := by
  fin_cases i <;> simp [e8values]

theorem abs_eightKernel_eval (n : ℕ) (x : ℝ) :
    |((eightKernel n).map (Int.castRingHom ℝ)).eval x| =
      (∏ i, e8values x i ^ e8weights n i) ^ 2 := by
  simp [eightKernel, e8values, e8weights, Fin.prod_univ_succ,
    eval_Q1, eval_Q2, eval_Q3, eval_Q4, eval_Q5, eval_Q6, eval_Q7,
    kQ8, abs_mul, abs_pow, mul_pow, ← pow_mul]
  ring_nf

/-- Fixed-weight certificate factors for the every-index kernel. -/
def fs8 : List QFac :=
  [⟨-3, 1, 0, 6984⟩, ⟨-2, 1, 0, 5139⟩, ⟨-4, 1, 0, 4538⟩,
    ⟨-12, 5, 0, 1435⟩, ⟨144, -102, 17, 309⟩, ⟨144, -108, 19, 320⟩,
    ⟨48, -35, 6, 292⟩, ⟨96, -72, 13, 31⟩]

theorem prodR_fs8 (x : ℝ) : prodR fs8 x = ∏ i, e8values x i ^ e8ideal i := by
  simp [prodR, fs8, QFac.evalR, e8values, e8ideal, Fin.prod_univ_succ]
  ring_nf

/-- A uniform evaluation envelope for all rounded kernels after the fixed
shift. Its only analytic input is the ideal kernel's fixed-weight bound. -/
theorem eightKernel_eval_le_of_cert (t : ℕ) (x R : ℝ) (M : Fin 8 → ℝ)
    (hM : ∀ i, 1 ≤ M i) (hxM : ∀ i, e8values x i ≤ M i)
    (hR : 0 ≤ R) (hcert : prodR fs8 x ≤ R ^ 10000) :
    |((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x| ≤
      (∏ i, M i ^ e8surplus i) ^ 2 * R ^ (2 * t) := by
  rw [abs_eightKernel_eval]
  rw [prodR_fs8] at hcert
  have h := prod_pow_le_of_scaled_bounds (e8values x) M (e8weights (t + 323))
    e8ideal e8surplus 10000 t R (by norm_num) (e8values_nonneg x) hxM hM hR
    (e8weights_scaled_bounds t) hcert
  have hp0 : 0 ≤ ∏ i, e8values x i ^ e8weights (t + 323) i :=
    Finset.prod_nonneg (fun i _ => pow_nonneg (e8values_nonneg x i) _)
  have h' := pow_le_pow_left₀ hp0 h 2
  simpa [mul_pow, ← pow_mul, Nat.mul_comm t 2] using h'

/-- Factor majorants valid simultaneously on both integration intervals. -/
def e8intervalBounds : Fin 8 → ℝ := ![1, 2, 2, 8, 9, 16, 4, 16]

theorem e8intervalBounds_one (i : Fin 8) : 1 ≤ e8intervalBounds i := by
  fin_cases i <;> norm_num [e8intervalBounds]

theorem e8values_le_intervalBounds {x : ℝ} (hx : x ∈ Set.Icc (2 : ℝ) 4)
    (i : Fin 8) : e8values x i ≤ e8intervalBounds i := by
  have hq : x ^ 2 ≤ 6 * x - 8 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  fin_cases i <;> simp only [e8values, e8intervalBounds, Matrix.cons_val_zero',
    Matrix.cons_val_succ'] <;> rw [abs_le] <;>
    constructor <;> nlinarith only [hx.1, hx.2, hq, sq_nonneg (x - 3),
      sq_nonneg (19 * x - 54), sq_nonneg (12 * x - 35), sq_nonneg (13 * x - 36)]

/-- Explicit uniform loss from rounding the exponents, on `[2,4]`. -/
noncomputable def e8remainderC : ℝ := (∏ i, e8intervalBounds i ^ e8surplus i) ^ 2

theorem e8remainderC_one : 1 ≤ e8remainderC := by
  apply one_le_pow₀
  exact Finset.one_le_prod₀ (fun i _ => one_le_pow₀ (e8intervalBounds_one i))

/-- The actual rounded kernel has a uniform exponential envelope on both
intervals, conditional only on a fixed-weight partition certificate. -/
theorem eightKernel_pointwise_of_cert {A lo hi : ℚ} {l : List ℚ}
    (hcert : coverOK fs8 10000 A lo hi l = true)
    (hlo : (2 : ℝ) ≤ lo) (hhi : (hi : ℝ) ≤ 4)
    (t : ℕ) {x : ℝ} (hxlo : (lo : ℝ) ≤ x) (hxhi : x ≤ hi) :
    |((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x /
      x ^ (2 * (t + 323) + 1)| ≤ e8remainderC * (A : ℝ) ^ (2 * t) := by
  have hx2 : 2 ≤ x := hlo.trans hxlo
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hA : (0 : ℝ) ≤ A := by exact_mod_cast coverOK_A_nonneg hcert
  have hb := eightKernel_eval_le_of_cert t x ((A : ℝ) * x) e8intervalBounds
    e8intervalBounds_one (e8values_le_intervalBounds ⟨hx2, hxhi.trans hhi⟩)
    (mul_nonneg hA hx0.le) (coverOK_sound l lo hi hcert x hxlo hxhi)
  rw [abs_div, abs_of_pos (pow_pos hx0 _), div_le_iff₀ (pow_pos hx0 _)]
  calc _ ≤ e8remainderC * ((A : ℝ) * x) ^ (2 * t) := hb
    _ = (e8remainderC * (A : ℝ) ^ (2 * t)) * x ^ (2 * t) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega))
      (mul_nonneg (zero_le_one.trans e8remainderC_one) (pow_nonneg hA _))

/-- Both remainder integrals inherit the uniform rounded-weight envelope. -/
theorem eightKernel_rem_of_cert {A lo hi : ℚ} {l : List ℚ}
    (hcert : coverOK fs8 10000 A lo hi l = true)
    (hlo : (2 : ℝ) ≤ lo) (hhi : (hi : ℝ) ≤ 4) (hlh : (lo : ℝ) ≤ hi)
    (hlen : (hi : ℝ) - lo ≤ 1) (t : ℕ) :
    |kInt eightKernel (fun n => 2 * n) lo hi (t + 323)| ≤
      e8remainderC * (A : ℝ) ^ (2 * t) := by
  have hA : (0 : ℝ) ≤ A := by exact_mod_cast coverOK_A_nonneg hcert
  have hC : 0 ≤ e8remainderC * (A : ℝ) ^ (2 * t) :=
    mul_nonneg (zero_le_one.trans e8remainderC_one) (pow_nonneg hA _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (lo : ℝ)) (b := hi) (C := e8remainderC * (A : ℝ) ^ (2 * t))
    (f := fun x => ((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x /
      x ^ (2 * (t + 323) + 1)) (fun x hx => by
        rw [Set.uIoc_of_le hlh] at hx
        exact eightKernel_pointwise_of_cert hcert hlo hhi t hx.1.le hx.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlh)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hlen hC).trans_eq (mul_one _))

end CollatzMoonshot.FrontA.TwoLog
