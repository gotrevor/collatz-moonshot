/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernel

/-!
# Simultaneous forms at each index: no three-block window

`measure_of_form_family` uses a family of forms at each index, with a nonzero
elimination integer in that family. Its constant contains `β`, replacing the
`β^3` of the old three-consecutive-block criterion. This is an abstract engine;
instantiating the every-n eight-factor kernel still requires its quantitative
bounds and same-index determinant.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real

/-- Explicit transference with simultaneous forms at each index. The ceiling
costs one factor `β`; there is no additional nonvanishing-window loss. -/
theorem measure_of_form_family {ι : Type*} (θ₁ θ₂ : ℝ)
    (A₁ A₂ B : ℕ → ι → ℤ) (C₀ α β μ : ℝ)
    (hC₀ : 1 ≤ C₀) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 1 ≤ β)
    (hμ : Real.log β ≤ μ * Real.log α⁻¹)
    (hL₁ : ∀ t i, |(A₁ t i : ℝ) + B t i * θ₁| ≤ C₀ * α ^ t)
    (hL₂ : ∀ t i, |(A₂ t i : ℝ) + B t i * θ₂| ≤ C₀ * α ^ t)
    (hB : ∀ t i, |(B t i : ℝ)| ≤ C₀ * β ^ t)
    (hnv : ∀ p q r : ℤ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) → ∀ t₀ : ℕ,
      ∃ i, p * B t₀ i - q * A₁ t₀ i - r * A₂ t₀ i ≠ 0)
    (p q r : ℤ) (hpqr : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * C₀ * β * (6 * C₀) ^ μ) / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ μ
      ≤ |(p : ℝ) + q * θ₁ + r * θ₂| := by
  set H : ℝ := max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|) with hHdef
  have hqleH : |(q : ℝ)| ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
  have hrleH : |(r : ℝ)| ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpleH : |(p : ℝ)| ≤ H := le_max_left _ _
  have hH1 : 1 ≤ H := by
    rcases hpqr with hp | hq | hr
    · have hb : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs hp
      linarith [hpleH]
    · have hb : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
      linarith [hqleH]
    · have hb : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
      linarith [hrleH]
  have hHpos : 0 < H := by linarith
  set S : ℝ := |(q : ℝ)| + |(r : ℝ)| with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hSH : S ≤ 2 * H := by linarith
  set y : ℝ := 2 * C₀ * (S + 1) with hydef
  have hy2 : 2 ≤ y := by
    rw [hydef]
    have : (1 : ℝ) ≤ S + 1 := by linarith
    have := mul_le_mul hC₀ this zero_le_one (by linarith)
    linarith
  have hypos : 0 < y := by linarith
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  set la : ℝ := Real.log α⁻¹ with hladef
  have hla : 0 < la := by
    rw [hladef]; apply Real.log_pos; rw [one_lt_inv₀ hα0]; exact hα1
  have hlogα : Real.log α = -la := by rw [hladef, Real.log_inv]; ring
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hμ0 : 0 ≤ μ := by
    by_contra h
    push_neg at h
    have : μ * la < 0 := mul_neg_of_neg_of_pos h hla
    linarith
  set T : ℝ := Real.log y / la with hTdef
  have hT0 : 0 ≤ T := div_nonneg hlogy hla.le
  let t : ℕ := ⌈T⌉₊
  obtain ⟨i, hn⟩ := hnv p q r hpqr t
  have hTt : T ≤ (t : ℝ) := Nat.le_ceil T
  have htT : (t : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT0).le
  -- the remainder rate at `t` beats `1/y`
  have hαt : α ^ t ≤ y⁻¹ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hα0, hlogα]
    have hTla : -la * T = -Real.log y := by rw [hTdef]; field_simp
    calc Real.exp (-la * (t : ℝ)) ≤ Real.exp (-la * T) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonpos_left hTt (by linarith)
      _ = y⁻¹ := by rw [hTla, Real.exp_neg, Real.exp_log hypos]
  -- the elimination identity gives `|B·Λ| ≥ 1/2`
  set Λ : ℝ := (p : ℝ) + q * θ₁ + r * θ₂ with hΛdef
  set n : ℤ := p * B t i - q * A₁ t i - r * A₂ t i with hndef
  have hid : (B t i : ℝ) * Λ = (n : ℝ) + q * ((A₁ t i : ℝ) + B t i * θ₁) + r * ((A₂ t i : ℝ) + B t i * θ₂) := by
    rw [hΛdef, hndef]; push_cast; ring
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hrem : |(q : ℝ) * ((A₁ t i : ℝ) + B t i * θ₁) + r * ((A₂ t i : ℝ) + B t i * θ₂)| ≤ S * C₀ * y⁻¹ := by
    have hCα : C₀ * α ^ t ≤ C₀ * y⁻¹ := mul_le_mul_of_nonneg_left hαt (by linarith)
    calc |(q : ℝ) * ((A₁ t i : ℝ) + B t i * θ₁) + r * ((A₂ t i : ℝ) + B t i * θ₂)|
        ≤ |(q : ℝ) * ((A₁ t i : ℝ) + B t i * θ₁)| + |(r : ℝ) * ((A₂ t i : ℝ) + B t i * θ₂)| :=
          abs_add_le _ _
      _ = |(q : ℝ)| * |(A₁ t i : ℝ) + B t i * θ₁| + |(r : ℝ)| * |(A₂ t i : ℝ) + B t i * θ₂| := by
          rw [abs_mul, abs_mul]
      _ ≤ |(q : ℝ)| * (C₀ * y⁻¹) + |(r : ℝ)| * (C₀ * y⁻¹) := by
          gcongr
          · exact le_trans (hL₁ t i) hCα
          · exact le_trans (hL₂ t i) hCα
      _ = S * C₀ * y⁻¹ := by rw [hSdef]; ring
  have hhalf : S * C₀ * y⁻¹ ≤ 1 / 2 := by
    have hC0 : 0 < C₀ := by linarith
    rw [hydef, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : S * C₀ = (1 / 2) * (2 * C₀ * S) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have : 2 * C₀ * S ≤ 2 * C₀ * (S + 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hBΛ : 1 / 2 ≤ |(B t i : ℝ)| * |Λ| := by
    rw [← abs_mul, hid]
    have := abs_sub_abs_le_abs_sub (n : ℝ)
      (-((q : ℝ) * ((A₁ t i : ℝ) + B t i * θ₁) + r * ((A₂ t i : ℝ) + B t i * θ₂)))
    rw [sub_neg_eq_add, abs_neg] at this
    have hassoc : (n : ℝ) + q * ((A₁ t i : ℝ) + B t i * θ₁) + r * ((A₂ t i : ℝ) + B t i * θ₂)
        = (n : ℝ) + ((q : ℝ) * ((A₁ t i : ℝ) + B t i * θ₁) + r * ((A₂ t i : ℝ) + B t i * θ₂)) := by ring
    rw [hassoc]
    linarith
  -- the denominator envelope
  have hβpos : 0 < β := by linarith
  have hβT : β ^ T ≤ y ^ μ := by
    rw [Real.rpow_def_of_pos hβpos, Real.rpow_def_of_pos hypos]
    apply Real.exp_le_exp.mpr
    rw [hTdef]
    have : Real.log β * (Real.log y / la) = Real.log y * (Real.log β / la) := by ring
    rw [this]
    have hq : Real.log β / la ≤ μ := by rw [div_le_iff₀ hla]; exact hμ
    exact mul_le_mul_of_nonneg_left hq hlogy
  have hβt : β ^ t ≤ β * y ^ μ := by
    rw [← Real.rpow_natCast]
    calc β ^ (t : ℝ) ≤ β ^ (T + 1) := Real.rpow_le_rpow_of_exponent_le hβ htT
      _ = β ^ T * β := by rw [Real.rpow_add hβpos, Real.rpow_one]
      _ ≤ y ^ μ * β := by gcongr
      _ = β * y ^ μ := by ring
  have hyH : y ≤ 6 * C₀ * H := by
    rw [hydef]
    have h3 : S + 1 ≤ 3 * H := by linarith
    have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * C₀)
    linarith
  have hyμ : y ^ μ ≤ (6 * C₀) ^ μ * H ^ μ := by
    rw [← Real.mul_rpow (by linarith) hHpos.le]
    exact Real.rpow_le_rpow hypos.le (by linarith) hμ0
  have hBle : |(B t i : ℝ)| ≤ C₀ * β * (6 * C₀) ^ μ * H ^ μ := by
    calc |(B t i : ℝ)| ≤ C₀ * β ^ t := hB t i
      _ ≤ C₀ * (β * y ^ μ) := by gcongr
      _ ≤ C₀ * (β * ((6 * C₀) ^ μ * H ^ μ)) := by gcongr
      _ = C₀ * β * (6 * C₀) ^ μ * H ^ μ := by ring
  have hBpos : 0 < |(B t i : ℝ)| := by
    rcases (abs_nonneg (B t i : ℝ)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hBΛ; linarith
  have hΛ : 1 / (2 * |(B t i : ℝ)|) ≤ |Λ| := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 2 ≤ |Λ| * |(B t i : ℝ)| := by rw [mul_comm]; exact hBΛ
    linarith
  calc 1 / (2 * C₀ * β * (6 * C₀) ^ μ) / H ^ μ
      = 1 / (2 * (C₀ * β * (6 * C₀) ^ μ * H ^ μ)) := by
        rw [div_div]; ring_nf
    _ ≤ 1 / (2 * |(B t i : ℝ)|) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
    _ ≤ |Λ| := hΛ

end CollatzMoonshot.FrontA.TwoLog
