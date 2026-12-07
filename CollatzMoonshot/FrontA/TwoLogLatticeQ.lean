/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogLatticeWide

/-!
# Lattice steps at a rational exponent

`LatG.step_cover` covers a height range at an integer exponent `k`.  Non-integer targets (the
unconditional kernel exponent at the staircase rate is `≈ 8.27`, so `8.5` is the next target)
need `k = kn/kd`: `f·kd ≤ kn·g` and `10^g ≤ H ≤ X` give `H^(−kn/kd) ≤ |a + b log 2 + d log 3|`
(`LatG.step_cover_q`, `LatG.step_cover_rhin_q`).
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real

namespace LatG

theorem pow_le_rpow_q (f kn kd g : ℕ) (hkd : 0 < kd) (hg : f * kd ≤ kn * g) {H : ℝ}
    (hlo : (10 : ℝ) ^ g ≤ H) :
    (10 : ℝ) ^ f ≤ H ^ ((kn : ℝ) / kd) := by
  have hkdR : (0 : ℝ) < kd := by exact_mod_cast hkd
  have hf : (f : ℝ) ≤ (kn : ℝ) / kd * g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hkdR]
    exact_mod_cast hg
  have h10g : (0 : ℝ) ≤ (10 : ℝ) ^ g := by positivity
  calc (10 : ℝ) ^ f = (10 : ℝ) ^ ((f : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (10 : ℝ) ^ ((kn : ℝ) / kd * g) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hf
    _ = ((10 : ℝ) ^ ((g : ℕ) : ℝ)) ^ ((kn : ℝ) / kd) := by
        rw [← Real.rpow_mul (by norm_num), mul_comm]
    _ = ((10 : ℝ) ^ g) ^ ((kn : ℝ) / kd) := by rw [Real.rpow_natCast]
    _ ≤ H ^ ((kn : ℝ) / kd) := Real.rpow_le_rpow h10g hlo (by positivity)

/-- **One step at the exponent `kn/kd`** (full height). -/
theorem step_cover_q (L : LatG) {lo2 hi2 lo3 hi3 : ℚ}
    (hl2 : (lo2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (hi2 : ℝ))
    (hl3 : (lo3 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (hi3 : ℝ))
    (h : L.check lo2 hi2 lo3 hi3 = true) (kn kd g : ℕ) (hkd : 0 < kd) (hg : L.f * kd ≤ kn * g)
    (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hlo : (10 : ℝ) ^ g ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|))
    (hhi : max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) ≤ L.X) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-((kn : ℝ) / kd))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H := max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) with hH
  have hb : |(b : ℝ)| ≤ L.X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hhi
  have hd : |(d : ℝ)| ≤ L.X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hhi
  have hl := L.lam_ge hl2 hl3 h a b d hne hb hd
  have hgpos : (0 : ℝ) < 10 ^ g := by positivity
  have hHpos : 0 < H := lt_of_lt_of_le hgpos hlo
  rw [Real.rpow_neg hHpos.le]
  refine le_trans ?_ hl
  rw [one_div]
  exact inv_anti₀ (by positivity) (pow_le_rpow_q L.f kn kd g hkd hg hlo)

/-- **One step at the exponent `kn/kd`**, Rhin's height `max(|b|,|d|)`. -/
theorem step_cover_rhin_q (L : LatG) {lo2 hi2 lo3 hi3 : ℚ}
    (hl2 : (lo2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (hi2 : ℝ))
    (hl3 : (lo3 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (hi3 : ℝ))
    (h : L.check lo2 hi2 lo3 hi3 = true) (kn kd g : ℕ) (hkd : 0 < kd) (hg : L.f * kd ≤ kn * g)
    (a b d : ℤ) (hlo : (10 : ℝ) ^ g ≤ max |(b : ℝ)| |(d : ℝ)|)
    (hhi : max |(b : ℝ)| |(d : ℝ)| ≤ L.X) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-((kn : ℝ) / kd))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H := max |(b : ℝ)| |(d : ℝ)| with hH
  have hgpos : (0 : ℝ) < 10 ^ g := by positivity
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨-, hb0, hd0⟩ := hc
    have h0 : H = 0 := by rw [hH, hb0, hd0]; simp
    linarith
  have hb : |(b : ℝ)| ≤ L.X := le_trans (le_max_left _ _) hhi
  have hd : |(d : ℝ)| ≤ L.X := le_trans (le_max_right _ _) hhi
  have hl := L.lam_ge hl2 hl3 h a b d hne hb hd
  have hHpos : 0 < H := lt_of_lt_of_le hgpos hlo
  rw [Real.rpow_neg hHpos.le]
  refine le_trans ?_ hl
  rw [one_div]
  exact inv_anti₀ (by positivity) (pow_le_rpow_q L.f kn kd g hkd hg hlo)

end LatG

end CollatzMoonshot.FrontA.TwoLog
