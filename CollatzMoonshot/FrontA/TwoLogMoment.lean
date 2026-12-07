/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernel

/-!
# A determinant from three shifts of one nonnegative kernel

The rows have moments of orders 0, 1, 2 on the two disjoint intervals. Their
central coefficients alternate signs. Consequently all cofactors have the
same sign: no rate separation or three-block window is necessary.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real Set

set_option maxHeartbeats 1000000

/-- Strict bounds for a weighted mean, from an interior positive witness. -/
theorem weighted_integral_bounds (f w : ℝ → ℝ) (a b A B : ℝ)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hwbound : ∀ x ∈ Icc a b, A ≤ w x ∧ w x ≤ B)
    (hpos : ∃ x ∈ Icc a b, 0 < f x ∧ A < w x ∧ w x < B) :
    A * (∫ x in a..b, f x) < (∫ x in a..b, w x * f x) ∧
    (∫ x in a..b, w x * f x) < B * (∫ x in a..b, f x) := by
  rcases hpos with ⟨c, hc, hfc, hAc, hcB⟩
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (continuousOn_const.mul hf) (hw.mul hf)
    · intro x hx
      exact mul_le_mul_of_nonneg_right (hwbound x ⟨hx.1.le, hx.2⟩).1
        (hf0 x ⟨hx.1.le, hx.2⟩)
    · exact ⟨c, hc, mul_lt_mul_of_pos_right hAc hfc⟩
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (hw.mul hf) (continuousOn_const.mul hf)
    · intro x hx
      exact mul_le_mul_of_nonneg_right (hwbound x ⟨hx.1.le, hx.2⟩).2
        (hf0 x ⟨hx.1.le, hx.2⟩)
    · exact ⟨c, hc, mul_lt_mul_of_pos_right hcB hfc⟩

/-- The first three moments of a positive mass in a positive interval. -/
theorem positive_interval_moment_bounds (f : ℝ → ℝ) (a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hpos : ∃ x ∈ Ioo a b, 0 < f x) :
    let m0 := ∫ x in a..b, f x
    let m1 := ∫ x in a..b, x * f x
    let m2 := ∫ x in a..b, x ^ 2 * f x
    0 < m0 ∧ 0 < m1 ∧
      a * m0 < m1 ∧ m1 < b * m0 ∧
      a * m1 < m2 ∧ m2 < b * m1 ∧
      a ^ 2 * m0 < m2 ∧ m2 < b ^ 2 * m0 := by
  dsimp only
  rcases hpos with ⟨c, hc, hfc⟩
  have hc' : c ∈ Icc a b := ⟨hc.1.le, hc.2.le⟩
  have hc0 : 0 < c := ha.trans hc.1
  have hb : 0 < b := ha.trans hab
  have hm0 : 0 < ∫ x in a..b, f x :=
    intervalIntegral.integral_pos hab hf
      (fun x hx => hf0 x ⟨hx.1.le, hx.2⟩) ⟨c, hc', hfc⟩
  have h01 := weighted_integral_bounds f (fun x => x) a b a b hab hf
    continuousOn_id hf0 (fun _ hx => hx) ⟨c, hc', hfc, hc⟩
  have hm1 : 0 < ∫ x in a..b, x * f x := (mul_pos ha hm0).trans h01.1
  have h12 := weighted_integral_bounds (fun x => x * f x) (fun x => x)
    a b a b hab (continuousOn_id.mul hf) continuousOn_id
    (fun x hx => mul_nonneg (ha.le.trans hx.1) (hf0 x hx))
    (fun _ hx => hx) ⟨c, hc', mul_pos hc0 hfc, hc⟩
  have h02 := weighted_integral_bounds f (fun x => x ^ 2) a b (a ^ 2) (b ^ 2)
    hab hf (continuousOn_id.pow 2) hf0
    (fun x hx => ⟨by nlinarith only [ha, hx.1, sq_nonneg (x - a)],
      by nlinarith only [ha, hx.1, hx.2, sq_nonneg (b - x)]⟩)
    ⟨c, hc', hfc, by nlinarith only [ha, hc.1, sq_nonneg (c - a)],
      by nlinarith only [hc0, hc.2, sq_nonneg (b - c)]⟩
  have heq : (fun x => x * (x * f x)) = (fun x => x ^ 2 * f x) := by
    funext x; ring
  rw [heq] at h12
  exact ⟨hm0, hm1, h01.1, h01.2, h12.1, h12.2, h02.1, h02.2⟩

/-- **Same-index nondegeneracy.** Three shifts of a nonnegative kernel give a
positive determinant when the central coefficients have signs `+, -, +`.
An interior positive witness on each interval suffices; no ratio gap is assumed. -/
theorem moment_det_positive
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 2 3))
    (hg : ContinuousOn g (Icc 3 4))
    (hf0 : ∀ x ∈ Icc (2 : ℝ) 3, 0 ≤ f x)
    (hg0 : ∀ x ∈ Icc (3 : ℝ) 4, 0 ≤ g x)
    (hfpos : ∃ x ∈ Ioo (2 : ℝ) 3, 0 < f x)
    (hgpos : ∃ x ∈ Ioo (3 : ℝ) 4, 0 < g x)
    (c0 c1 c2 : ℝ) (hc0 : 0 < c0) (hc1 : c1 ≤ 0) (hc2 : 0 ≤ c2) :
    0 < (Matrix.of
      ![![c0, ∫ x in (2 : ℝ)..3, f x, ∫ x in (3 : ℝ)..4, g x],
        ![c1, ∫ x in (2 : ℝ)..3, x * f x, ∫ x in (3 : ℝ)..4, x * g x],
        ![c2, ∫ x in (2 : ℝ)..3, x ^ 2 * f x, ∫ x in (3 : ℝ)..4, x ^ 2 * g x]]).det := by
  obtain ⟨hp0, hp1, hp01l, hp01u, hp12l, hp12u, hp02l, hp02u⟩ :=
    positive_interval_moment_bounds f 2 3 (by norm_num) (by norm_num) hf hf0 hfpos
  obtain ⟨hq0, hq1, hq01l, hq01u, hq12l, hq12u, hq02l, hq02u⟩ :=
    positive_interval_moment_bounds g 3 4 (by norm_num) (by norm_num) hg hg0 hgpos
  set p0 := ∫ x in (2 : ℝ)..3, f x
  set p1 := ∫ x in (2 : ℝ)..3, x * f x
  set p2 := ∫ x in (2 : ℝ)..3, x ^ 2 * f x
  set q0 := ∫ x in (3 : ℝ)..4, g x
  set q1 := ∫ x in (3 : ℝ)..4, x * g x
  set q2 := ∫ x in (3 : ℝ)..4, x ^ 2 * g x
  have h01 : 0 < p0 * q1 - q0 * p1 := by nlinarith [mul_lt_mul_of_pos_left hq01l hp0, mul_lt_mul_of_pos_left hp01u hq0]
  have h02 : 0 < p0 * q2 - q0 * p2 := by nlinarith [mul_lt_mul_of_pos_left hq02l hp0, mul_lt_mul_of_pos_left hp02u hq0]
  have h12 : 0 < p1 * q2 - q1 * p2 := by nlinarith [mul_lt_mul_of_pos_left hq12l hp1, mul_lt_mul_of_pos_left hp12u hq1]
  have hsum : 0 < c0 * (p1 * q2 - q1 * p2) - c1 * (p0 * q2 - q0 * p2) +
      c2 * (p0 * q1 - q0 * p1) := by
    have := mul_pos hc0 h12
    have := mul_nonpos_of_nonpos_of_nonneg hc1 h02.le
    have := mul_nonneg hc2 h01.le
    linarith
  convert hsum using 1 <;>
    simp [Matrix.det_fin_three, p0, p1, p2, q0, q1, q2] <;> ring

end CollatzMoonshot.FrontA.TwoLog
