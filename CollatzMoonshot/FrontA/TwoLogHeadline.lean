/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelSevenMeasure

/-!
# Effective linear-independence measures for `{1, log 2, log 3}`

The kernel modules work in the basis `{1, log(3/2), log(4/3)}`.  This module transfers to the standard
basis (`a + b·log 2 + d·log 3 = a + (b+2d)·log(3/2) + (b+d)·log(4/3)`, heights grow by at most
`3`) and states the results in two **effective** forms:

* **explicit constant** (`log23_explicit_*`): `c / H^μ ≤ |a + b·log 2 + d·log 3|` for every nonzero
  `(a, b, d)`, with `c` a closed-form real (`cTrudgian7`, `cRS7`, `cElem7`);
* **explicit threshold, Rhin's form** (`log23_rhinStyle_trudgian`): `|a + b·log 2 + d·log 3| ≥
  H^(−7.6)` for every `H ≥ H₀`, `H₀` explicit.  Rhin 1987 has `H^(−7.616)` for `H ≥ H₀` with `H₀`
  not stated.

**Why the explicit forms are the headline.**  The `∃ c` statements
`EffectiveTwoLogMeasure μ` / `EffectiveLog23Measure μ` do not encode effectivity: Chudnovsky
(arXiv:2611.30820, Nov 2026) states an *ineffective* measure with exponent `2 + ε`, which implies
both statements for every `μ > 2` (`effectiveRhinExponent_of_chudnovsky`).  Only statements whose
constant or threshold is an explicit term carry effective content.
-/

namespace CollatzMoonshot.FrontA.TwoLog

/-- A linear-independence measure for `{1, log 2, log 3}` with exponent `μ`:
`∃ c > 0, c / H^μ ≤ |a + b·log 2 + d·log 3|` for all nonzero integer `(a, b, d)`.
**Not effective as stated** (an `∃`); see the module docstring. -/
def EffectiveLog23Measure (μ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a b d : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) →
    c / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ μ
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3|

theorem one_le_height {a b d : ℤ} (h : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    1 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) := by
  rcases h with h | h | h
  · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_left _ _)
  · exact le_trans (by exact_mod_cast Int.one_le_abs h)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (by exact_mod_cast Int.one_le_abs h)
      (le_trans (le_max_right _ _) (le_max_right _ _))

/-- `c / (3H)^μ ≤ c / H'^μ` when `0 < H' ≤ 3H`, rewritten as `c / 3^μ / H^μ`. -/
theorem div_rpow_three_le {c μ H H' : ℝ} (hc : 0 ≤ c) (hμ : 0 ≤ μ) (hH : 0 ≤ H) (hH' : 0 < H')
    (hHH : H' ≤ 3 * H) : c / 3 ^ μ / H ^ μ ≤ c / H' ^ μ := by
  rw [div_div, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hH]
  exact div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos hH' μ)
    (Real.rpow_le_rpow hH'.le hHH hμ)

/-- **Explicit change of basis** `(3/2, 4/3) → (2, 3)`: constant `c ↦ c/3^μ`. -/
theorem log23_of_twoLog {μ c : ℝ} (hμ : 0 ≤ μ) (hc : 0 ≤ c)
    (hm : ∀ p q r : ℤ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) →
      c / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ μ
        ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)|)
    (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    c / 3 ^ μ / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ μ
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have hne' : a ≠ 0 ∨ b + 2 * d ≠ 0 ∨ b + d ≠ 0 := by
    rcases hne with h | h | h
    · exact Or.inl h
    · by_cases h1 : b + d = 0
      · right; left; omega
      · right; right; exact h1
    · by_cases h1 : b + d = 0
      · right; left; omega
      · right; right; exact h1
  have key := hm a (b + 2 * d) (b + d) hne'
  have hform : (a : ℝ) + ((b + 2 * d : ℤ) : ℝ) * Real.log (3 / 2)
      + ((b + d : ℤ) : ℝ) * Real.log (4 / 3) = (a : ℝ) + b * Real.log 2 + d * Real.log 3 := by
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hform] at key
  have hH1 := one_le_height hne
  have hH'1 := one_le_height hne'
  have ha : |(a : ℝ)| ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) := le_max_left _ _
  have hb : |(b : ℝ)| ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hd : |(d : ℝ)| ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : |((b + 2 * d : ℤ) : ℝ)| ≤ 3 * max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) := by
    push_cast
    have e : |2 * (d : ℝ)| = 2 * |(d : ℝ)| := by rw [abs_mul]; norm_num
    linarith [abs_add_le (b : ℝ) (2 * (d : ℝ))]
  have h2 : |((b + d : ℤ) : ℝ)| ≤ 3 * max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) := by
    push_cast
    linarith [abs_add_le (b : ℝ) (d : ℝ)]
  have hHH : max |(a : ℝ)| (max |((b + 2 * d : ℤ) : ℝ)| |((b + d : ℤ) : ℝ)|)
      ≤ 3 * max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) := max_le (by linarith) (max_le h1 h2)
  exact (div_rpow_three_le hc hμ (by linarith) (by linarith) hHH).trans key

/-- The `∃ c` form transfers too. -/
theorem EffectiveTwoLogMeasure.toLog23 {μ : ℝ} (hμ : 0 ≤ μ) (h : EffectiveTwoLogMeasure μ) :
    EffectiveLog23Measure μ := by
  obtain ⟨c, hc, hm⟩ := h
  exact ⟨c / 3 ^ μ, by positivity, log23_of_twoLog hμ hc.le hm⟩

/-- Reverse change of basis `(2, 3) → (3/2, 4/3)`:
`p + q·log(3/2) + r·log(4/3) = p + (2r − q)·log 2 + (q − r)·log 3`. -/
theorem EffectiveLog23Measure.toTwoLog {μ : ℝ} (hμ : 0 ≤ μ) (h : EffectiveLog23Measure μ) :
    EffectiveTwoLogMeasure μ := by
  obtain ⟨c, hc, hm⟩ := h
  refine ⟨c / 3 ^ μ, by positivity, ?_⟩
  intro p q r hne
  have hne' : p ≠ 0 ∨ 2 * r - q ≠ 0 ∨ q - r ≠ 0 := by
    rcases hne with h | h | h
    · exact Or.inl h
    · by_cases h1 : q - r = 0
      · right; left; omega
      · right; right; exact h1
    · by_cases h1 : q - r = 0
      · right; left; omega
      · right; right; exact h1
  have key := hm p (2 * r - q) (q - r) hne'
  have hform : (p : ℝ) + ((2 * r - q : ℤ) : ℝ) * Real.log 2 + ((q - r : ℤ) : ℝ) * Real.log 3
      = (p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3) := by
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hform] at key
  have hH1 := one_le_height hne
  have hH'1 := one_le_height hne'
  have hq : |(q : ℝ)| ≤ max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hr : |(r : ℝ)| ≤ max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : |((2 * r - q : ℤ) : ℝ)| ≤ 3 * max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|) := by
    push_cast
    have e : |2 * (r : ℝ)| = 2 * |(r : ℝ)| := by rw [abs_mul]; norm_num
    have t := abs_add_le (2 * (r : ℝ)) (-(q : ℝ))
    rw [abs_neg, ← sub_eq_add_neg] at t
    linarith
  have h2 : |((q - r : ℤ) : ℝ)| ≤ 3 * max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|) := by
    push_cast
    have t := abs_add_le (q : ℝ) (-(r : ℝ))
    rw [abs_neg, ← sub_eq_add_neg] at t
    linarith
  have hHH : max |(p : ℝ)| (max |((2 * r - q : ℤ) : ℝ)| |((q - r : ℤ) : ℝ)|)
      ≤ 3 * max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|) :=
    max_le (by linarith [le_max_left |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)]) (max_le h1 h2)
  exact (div_rpow_three_le hc.le hμ (by linarith) (by linarith) hHH).trans key

/-! ### Explicit constants -/

/-- The explicit constant of the seven-kernel measure under Trudgian. -/
noncomputable def cTrudgian7 : ℝ :=
  1 / (2 * (trudgianC₁ * 1) * ((Real.exp 1.00037 * (93 / 5)) ^ 2000) ^ (2 + 1) *
    (6 * (trudgianC₁ * 1)) ^ (7.55 : ℝ))

/-- The explicit constant under Rosser–Schoenfeld. -/
noncomputable def cRS7 : ℝ :=
  1 / (2 * (1 * 1) * ((Real.exp 1.03883 * (93 / 5)) ^ 2000) ^ (2 + 1) * (6 * (1 * 1)) ^ (8.21 : ℝ))

/-- The explicit constant of the unconditional measure. -/
noncomputable def cElem7 : ℝ :=
  1 / (2 * (Real.exp 330034 * 1) * ((Real.exp (33.2 / 30) * (93 / 5)) ^ 2000) ^ (2 + 1) *
    (6 * (Real.exp 330034 * 1)) ^ (9.72 : ℝ))

theorem cTrudgian7_pos : 0 < cTrudgian7 := by unfold cTrudgian7 trudgianC₁; positivity
theorem cRS7_pos : 0 < cRS7 := by unfold cRS7; positivity
theorem cElem7_pos : 0 < cElem7 := by unfold cElem7; positivity

/-- **Headline (explicit constant, Trudgian):** for every nonzero integer `(a, b, d)`,
`(cTrudgian7/3^7.55) / H^7.55 ≤ |a + b·log 2 + d·log 3|`.  Conditional only on the cited
`TrudgianPsi` (Trudgian 2016, explicit PNT). -/
theorem log23_explicit_trudgian (hT : TrudgianPsi) (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cTrudgian7 / 3 ^ (7.55 : ℝ) / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (7.55 : ℝ)
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  log23_of_twoLog (by norm_num) cTrudgian7_pos.le (sevenKernel_measure_trudgian hT) a b d hne

/-- **Explicit constant, Rosser–Schoenfeld:** exponent `8.21`. -/
theorem log23_explicit_RS (hRS : RosserSchoenfeldPsi) (a b d : ℤ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cRS7 / 3 ^ (8.21 : ℝ) / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (8.21 : ℝ)
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  log23_of_twoLog (by norm_num) cRS7_pos.le (sevenKernel_measure_RS hRS) a b d hne

/-- **Explicit constant, unconditional:** exponent `9.72`. -/
theorem log23_explicit_elementary (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    cElem7 / 3 ^ (9.72 : ℝ) / (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (9.72 : ℝ)
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  log23_of_twoLog (by norm_num) cElem7_pos.le sevenKernel_measure_elementary a b d hne

/-! ### Rhin's form: an explicit threshold -/

/-- From `c/H^μ ≤ L` and `H ≥ (1/c)^(1/(μ'−μ))`: `H^(−μ') ≤ L`. -/
theorem rpow_neg_le_of_measure {c μ μ' H L : ℝ} (hc : 0 < c) (hμ : μ < μ') (hH1 : 1 ≤ H)
    (hm : c / H ^ μ ≤ L) (hH0 : (1 / c) ^ (1 / (μ' - μ)) ≤ H) : H ^ (-μ') ≤ L := by
  have hHpos : 0 < H := by linarith
  have hδpos : 0 < μ' - μ := by linarith
  have h1 : 1 / c ≤ H ^ (μ' - μ) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (one_div_nonneg.mpr hc.le) _) hH0 hδpos.le
    rwa [← Real.rpow_mul (one_div_nonneg.mpr hc.le), one_div_mul_cancel hδpos.ne',
      Real.rpow_one] at this
  have h2 : H ^ (-μ') = 1 / (H ^ (μ' - μ) * H ^ μ) := by
    rw [← Real.rpow_add hHpos, sub_add_cancel, Real.rpow_neg hHpos.le, one_div]
  have hHμ := Real.rpow_pos_of_pos hHpos μ
  have hHδ := Real.rpow_pos_of_pos hHpos (μ' - μ)
  have h3 : 1 ≤ c * H ^ (μ' - μ) := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  rw [h2]
  refine le_trans ?_ hm
  rw [div_le_div_iff₀ (mul_pos hHδ hHμ) hHμ]
  nlinarith [mul_le_mul_of_nonneg_right h3 hHμ.le]

-- v4.36: non-module file sees `Real` bodies; whnf in elaboration needs the extra depth.
set_option maxRecDepth 20000 in
/-- **Headline (Rhin's form with an explicit threshold), under Trudgian:**
`|a + b·log 2 + d·log 3| ≥ H^(−7.6)` for all nonzero `(a, b, d)` of height
`H ≥ H₀ = (3^7.55/cTrudgian7)^20`.  Rhin 1987 states `H^(−7.616)` for `H ≥ H₀`, `H₀` unstated. -/
theorem log23_rhinStyle_trudgian (hT : TrudgianPsi) (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hH : (1 / (cTrudgian7 / 3 ^ (7.55 : ℝ))) ^ (1 / ((7.6 : ℝ) - 7.55))
      ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(7.6 : ℝ))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| :=
  rpow_neg_le_of_measure (div_pos cTrudgian7_pos (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num)
    (one_le_height hne) (log23_explicit_trudgian hT a b d hne) hH

/-! ### The `∃ c` statements -/

/-- Exponent `7.55` under Trudgian (`∃ c` form). -/
theorem log23Measure_trudgian (hT : TrudgianPsi) : EffectiveLog23Measure 7.55 :=
  (sevenKernel_effectiveMeasure hT).toLog23 (by norm_num)

/-- Exponent `8.21` under Rosser–Schoenfeld (`∃ c` form). -/
theorem log23Measure_RS (hRS : RosserSchoenfeldPsi) : EffectiveLog23Measure 8.21 :=
  (sevenKernel_effectiveMeasure_RS hRS).toLog23 (by norm_num)

/-- Exponent `9.72`, unconditional (`∃ c` form). -/
theorem log23Measure_elementary : EffectiveLog23Measure 9.72 :=
  sevenKernel_effectiveMeasure_elementary.toLog23 (by norm_num)

/-! ### Prior work: the `∃ c` form is implied by an ineffective theorem -/

/-- **Cited hypothesis (Chudnovsky, "Linear forms in logarithms of rational numbers: an
ineffective measure with the best possible exponent", arXiv:2611.30820, 23 Nov 2026).**  As
reported by the abstract: for multiplicatively independent positive rationals `a₁,…,aₙ` and every
`ε > 0` there is a constant `C > 0`, **not effective**, with
`|h₀ + h₁ log a₁ + … + hₙ log aₙ| ≥ C·H^(−n−ε)`; specialised here to `(2, 3)`, `n = 2`.
Transcribed from the arXiv abstract only; the paper body has not been checked against it.
Faithful-or-weaker as far as the abstract goes. -/
def ChudnovskyLog23 : Prop := ∀ ε : ℝ, 0 < ε → EffectiveLog23Measure (2 + ε)

/-- **The `∃ c` form does not capture effectivity.**  The
ineffective `ChudnovskyLog23` already implies `EffectiveRhinExponent` (and every
`EffectiveTwoLogMeasure μ`, `μ > 2`).  The effective content is in the explicit statements
(`log23_explicit_*`, `log23_rhinStyle_trudgian`). -/
theorem effectiveRhinExponent_of_chudnovsky (h : ChudnovskyLog23) : EffectiveRhinExponent :=
  ((h 1 one_pos).toTwoLog (by norm_num)).mono (by norm_num)

end CollatzMoonshot.FrontA.TwoLog
