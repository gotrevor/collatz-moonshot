/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogDusartLattice

/-!
# Reusing the small-height exponent-seven certificate

The existing exact small-height table already proves exponent seven.
Expose its soundness for every weaker exponent, without a new enumeration.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real

/-- The certified exponent-seven sign test implies every exponent at least seven. -/
theorem lam_ge_of_check_seven {μ : ℝ} (hμ : 7 ≤ μ) (a b d : ℤ) (Hq : ℚ) (H : ℝ) (hHq : (Hq : ℝ) = H) (hH : 2 ≤ H)
    (h : decide (Hq < 2) || decide (1 ≤ lamLo a b d * Hq ^ 7) ||
      decide (lamHi a b d * Hq ^ 7 ≤ -1) = true) :
    H ^ (-μ) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have hHpos : 0 < H := by linarith
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ H)
    (neg_le_neg hμ)) ?_
  rw [Real.rpow_neg hHpos.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hH9 : 0 < H ^ 7 := pow_pos hHpos 7
  obtain ⟨m1, m2⟩ := lam_mem a b d
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · have : ((Hq : ℚ) : ℝ) < 2 := by exact_mod_cast h
    rw [hHq] at this; linarith
  · have h' : ((1 : ℚ) : ℝ) ≤ ((lamLo a b d * Hq ^ 7 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [hHq] at h'
    have hlo : (H ^ 7)⁻¹ ≤ (lamLo a b d : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hH9]; linarith
    rw [abs_of_pos (by have := inv_pos.mpr hH9; linarith)]
    linarith
  · have h' : ((lamHi a b d * Hq ^ 7 : ℚ) : ℝ) ≤ ((-1 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [hHq] at h'
    have hhi : (lamHi a b d : ℝ) ≤ -(H ^ 7)⁻¹ := by
      have key : (lamHi a b d : ℝ) ≤ -1 / H ^ 7 := by rw [le_div_iff₀ hH9]; linarith
      rwa [neg_div, one_div] at key
    rw [abs_of_neg (by have := inv_pos.mpr hH9; linarith)]
    linarith

end CollatzMoonshot.FrontA.TwoLog
