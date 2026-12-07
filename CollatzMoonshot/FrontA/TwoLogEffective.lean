/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.RhinLiteSep
import CollatzMoonshot.FrontA.LogTwoThreeDigits
import CollatzMoonshot.FrontA.ChebyshevElementary

/-!
# An effective linear-independence measure for `{1, log(3/2), log(4/3)}` with a small
exponent

`RhinLiteSep.lean` proves `rhinLiteLIMeasure_explicit`: `c / H^436 ≤ |p + q·log(3/2) + r·log(4/3)|`.
The exponent `436` is not a feature of the Rhin-lite polynomial.  It is the price of the
denominator bound `lcmUpto N ≤ (22/5)^N`: with remainder rate `9/40` and coefficient rate `18`,
the Wu/Rhin transference gives the exponent

```text
  μ(γ) = log(18γ) / log(40/(9γ))      when lcmUpto N ≤ C·γ^N,
```

and `γ = 22/5` sits a hair below the threshold `40/9`, so `μ(22/5) ≈ 435`.  With `γ → e`
(the prime number theorem) the same polynomial gives `μ(e) ≈ 7.913`.

This module separates the two ingredients:

* `measure_of_form_sequence` — the **effective transference criterion** for an abstract sequence
  of simultaneous approximations `(B_t, A₁_t, A₂_t)` to `(θ₁, θ₂)` with remainder rate `α`,
  denominator rate `β` and a non-vanishing window of length `w + 1`.  Its exponent is
  `log β / log(1/α)` and its constant is fully explicit (no threshold `n(ε)`).  This is
  Wu 2003, Lemma 1 / Rhin 1987 §2, with the constant made explicit.
* `rhinLite_measure_of_lcm_bound` — the Rhin-lite instantiation for an arbitrary explicit
  denominator bound `lcmUpto (2000t) ≤ C₁·γ^(2000t)`.

and instantiates the second with three denominator bounds:

| denominator input | status | exponent |
|---|---|---|
| `(22/5)^N` (kernel certificates + mathlib Chebyshev) | proved | `436` (sanity: reproduces `RhinLiteSep`) |
| `ψ(x) ≤ log 4·x + 2√x·log x` (mathlib) | proved | `42` (`rhinLite_measure_unconditional`) |
| Chebyshev 1852, `ψ ≲ 1.1067·x` (`ChebyshevElementary.lean`) | proved | `10.39` (`rhinLite_measure_elementary`) |
| Rosser–Schoenfeld `ψ(x) ≤ 1.03883·x` | hypothesis `Prop` | `8.68` (`rhinLite_measure_RS`) |
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real CollatzMoonshot.FrontA

set_option maxRecDepth 100000

/-! ### The effective transference criterion -/

/-- **Effective transference (Wu 2003 Lemma 1, explicit constant).**

Let `(B_t, A₁_t, A₂_t)` be integer triples with
`|A_i(t) + B(t)·θ_i| ≤ C₀·α^t` (`0 < α < 1`) and `|B(t)| ≤ C₀·β^t` (`β ≥ 1`), and suppose every
nonzero `(p, q, r)` has `p·B(t) − q·A₁(t) − r·A₂(t) ≠ 0` for some `t` in every window
`[t₀, t₀ + w]`.  Then for every `μ ≥ log β / log(1/α)`:

`|p + q θ₁ + r θ₂| ≥ (1 / (2·C₀·β^(w+1)·(6C₀)^μ)) / H^μ`,  `H = max(|p|,|q|,|r|)`.

The proof selects `t₀ = ⌈log(2C₀(|q|+|r|+1)) / log(1/α)⌉`, so that the remainders contribute at
most `1/2` to the elimination identity `B·Λ = n + q·L₁ + r·L₂`. -/
theorem measure_of_form_sequence (θ₁ θ₂ : ℝ) (A₁ A₂ B : ℕ → ℤ) (C₀ α β μ : ℝ) (w : ℕ)
    (hC₀ : 1 ≤ C₀) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 1 ≤ β)
    (hμ : Real.log β ≤ μ * Real.log α⁻¹)
    (hL₁ : ∀ t, |(A₁ t : ℝ) + B t * θ₁| ≤ C₀ * α ^ t)
    (hL₂ : ∀ t, |(A₂ t : ℝ) + B t * θ₂| ≤ C₀ * α ^ t)
    (hB : ∀ t, |(B t : ℝ)| ≤ C₀ * β ^ t)
    (hnv : ∀ p q r : ℤ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) → ∀ t₀ : ℕ,
      ∃ t, t₀ ≤ t ∧ t ≤ t₀ + w ∧ p * B t - q * A₁ t - r * A₂ t ≠ 0)
    (p q r : ℤ) (hpqr : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * C₀ * β ^ (w + 1) * (6 * C₀) ^ μ) / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ μ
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
  obtain ⟨t, ht0, htw, hn⟩ := hnv p q r hpqr ⌈T⌉₊
  have hTt : T ≤ (t : ℝ) := le_trans (Nat.le_ceil T) (by exact_mod_cast ht0)
  have htT : (t : ℝ) ≤ T + (w + 1 : ℕ) := by
    have h1 : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one hT0
    have h2 : (t : ℝ) ≤ (⌈T⌉₊ : ℝ) + w := by exact_mod_cast htw
    push_cast; linarith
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
  set n : ℤ := p * B t - q * A₁ t - r * A₂ t with hndef
  have hid : (B t : ℝ) * Λ = (n : ℝ) + q * ((A₁ t : ℝ) + B t * θ₁) + r * ((A₂ t : ℝ) + B t * θ₂) := by
    rw [hΛdef, hndef]; push_cast; ring
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hrem : |(q : ℝ) * ((A₁ t : ℝ) + B t * θ₁) + r * ((A₂ t : ℝ) + B t * θ₂)| ≤ S * C₀ * y⁻¹ := by
    have hCα : C₀ * α ^ t ≤ C₀ * y⁻¹ := mul_le_mul_of_nonneg_left hαt (by linarith)
    calc |(q : ℝ) * ((A₁ t : ℝ) + B t * θ₁) + r * ((A₂ t : ℝ) + B t * θ₂)|
        ≤ |(q : ℝ) * ((A₁ t : ℝ) + B t * θ₁)| + |(r : ℝ) * ((A₂ t : ℝ) + B t * θ₂)| :=
          abs_add_le _ _
      _ = |(q : ℝ)| * |(A₁ t : ℝ) + B t * θ₁| + |(r : ℝ)| * |(A₂ t : ℝ) + B t * θ₂| := by
          rw [abs_mul, abs_mul]
      _ ≤ |(q : ℝ)| * (C₀ * y⁻¹) + |(r : ℝ)| * (C₀ * y⁻¹) := by
          gcongr
          · exact le_trans (hL₁ t) hCα
          · exact le_trans (hL₂ t) hCα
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
  have hBΛ : 1 / 2 ≤ |(B t : ℝ)| * |Λ| := by
    rw [← abs_mul, hid]
    have := abs_sub_abs_le_abs_sub (n : ℝ)
      (-((q : ℝ) * ((A₁ t : ℝ) + B t * θ₁) + r * ((A₂ t : ℝ) + B t * θ₂)))
    rw [sub_neg_eq_add, abs_neg] at this
    have hassoc : (n : ℝ) + q * ((A₁ t : ℝ) + B t * θ₁) + r * ((A₂ t : ℝ) + B t * θ₂)
        = (n : ℝ) + ((q : ℝ) * ((A₁ t : ℝ) + B t * θ₁) + r * ((A₂ t : ℝ) + B t * θ₂)) := by ring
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
  have hβt : β ^ t ≤ β ^ (w + 1) * y ^ μ := by
    rw [← Real.rpow_natCast]
    calc β ^ (t : ℝ) ≤ β ^ (T + (w + 1 : ℕ)) := Real.rpow_le_rpow_of_exponent_le hβ htT
      _ = β ^ T * β ^ (w + 1) := by rw [Real.rpow_add hβpos, Real.rpow_natCast]
      _ ≤ y ^ μ * β ^ (w + 1) := by gcongr
      _ = β ^ (w + 1) * y ^ μ := by ring
  have hyH : y ≤ 6 * C₀ * H := by
    rw [hydef]
    have h3 : S + 1 ≤ 3 * H := by linarith
    have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * C₀)
    linarith
  have hyμ : y ^ μ ≤ (6 * C₀) ^ μ * H ^ μ := by
    rw [← Real.mul_rpow (by linarith) hHpos.le]
    exact Real.rpow_le_rpow hypos.le (by linarith) hμ0
  have hBle : |(B t : ℝ)| ≤ C₀ * β ^ (w + 1) * (6 * C₀) ^ μ * H ^ μ := by
    calc |(B t : ℝ)| ≤ C₀ * β ^ t := hB t
      _ ≤ C₀ * (β ^ (w + 1) * y ^ μ) := by gcongr
      _ ≤ C₀ * (β ^ (w + 1) * ((6 * C₀) ^ μ * H ^ μ)) := by gcongr
      _ = C₀ * β ^ (w + 1) * (6 * C₀) ^ μ * H ^ μ := by ring
  have hBpos : 0 < |(B t : ℝ)| := by
    rcases (abs_nonneg (B t : ℝ)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hBΛ; linarith
  have hΛ : 1 / (2 * |(B t : ℝ)|) ≤ |Λ| := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 2 ≤ |Λ| * |(B t : ℝ)| := by rw [mul_comm]; exact hBΛ
    linarith
  calc 1 / (2 * C₀ * β ^ (w + 1) * (6 * C₀) ^ μ) / H ^ μ
      = 1 / (2 * (C₀ * β ^ (w + 1) * (6 * C₀) ^ μ * H ^ μ)) := by
        rw [div_div]; ring_nf
    _ ≤ 1 / (2 * |(B t : ℝ)|) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
    _ ≤ |Λ| := hΛ

/-! ### The Rhin-lite instantiation for an arbitrary explicit denominator bound -/

set_option maxHeartbeats 1000000 in
/-- **Rhin-lite measure from any explicit `lcmUpto` bound.**  If
`lcmUpto (2000t) ≤ C₁·γ^(2000t)` for every `t` (with `1 ≤ 18γ` and `9γ < 40`), then for every
`μ ≥ log(18γ) / log(40/(9γ))` the Rhin-lite forms give

`|p + q·log(3/2) + r·log(4/3)| ≥ (1/(2·C₁·((18γ)^2000)^3·(6C₁)^μ)) / H^μ`.

Remainder rate `α = (9γ/40)^2000`, denominator rate `β = (18γ)^2000` per block, window `w = 2`
(`rhinLite_nonvanishing_triple`). -/
theorem rhinLite_measure_of_lcm_bound (C₁ γ μ : ℝ) (hC₁ : 1 ≤ C₁) (hγ : 1 ≤ 18 * γ)
    (hγ' : 9 * γ < 40)
    (hlcm : ∀ t, (Nat.lcmUpto (rhinLiteEvenIndex t) : ℝ) ≤ C₁ * γ ^ rhinLiteEvenIndex t)
    (hμ : Real.log (18 * γ) ≤ μ * Real.log (40 / (9 * γ)))
    (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * C₁ * ((18 * γ) ^ 2000) ^ (2 + 1) * (6 * C₁) ^ μ)
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ μ
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hγpos : 0 < γ := by linarith
  have hbase0 : (0 : ℝ) < 9 * γ / 40 := by
    have : (0 : ℝ) < 9 * γ := by linarith
    exact div_pos this (by norm_num)
  have hα0 : (0 : ℝ) < (9 * γ / 40) ^ 2000 := pow_pos hbase0 _
  have hα1 : (9 * γ / 40) ^ 2000 < (1 : ℝ) :=
    pow_lt_one₀ hbase0.le (by rw [div_lt_one (by norm_num)]; exact hγ') (by norm_num)
  have hβ : (1 : ℝ) ≤ (18 * γ) ^ 2000 := one_le_pow₀ hγ
  have hidx : ∀ t, rhinLiteEvenIndex t = 2000 * t := rhinLiteEvenIndex_eq
  have hL : ∀ t (L : ℝ), 0 < L →
      L ≤ (Nat.lcmUpto (rhinLiteEvenIndex t) : ℝ) * (9 / 40 : ℝ) ^ rhinLiteEvenIndex t →
      |L| ≤ C₁ * ((9 * γ / 40) ^ 2000) ^ t := by
    intro t L hLpos hLle
    rw [abs_of_pos hLpos]
    calc L ≤ (Nat.lcmUpto (rhinLiteEvenIndex t) : ℝ) * (9 / 40 : ℝ) ^ rhinLiteEvenIndex t := hLle
      _ ≤ (C₁ * γ ^ rhinLiteEvenIndex t) * (9 / 40 : ℝ) ^ rhinLiteEvenIndex t :=
          mul_le_mul_of_nonneg_right (hlcm t) (pow_pos (by norm_num) _).le
      _ = C₁ * ((9 * γ / 40) ^ 2000) ^ t := by
          rw [hidx t, ← pow_mul, mul_assoc, ← mul_pow,
            show γ * (9 / 40 : ℝ) = 9 * γ / 40 by ring]
  refine measure_of_form_sequence (Real.log (3 / 2)) (Real.log (4 / 3)) rhinLiteA₁ rhinLiteA₂
    rhinLiteB C₁ ((9 * γ / 40) ^ 2000) ((18 * γ) ^ 2000) μ 2 hC₁ hα0 hα1 hβ ?_ ?_ ?_ ?_
    (fun p q r h t₀ => rhinLite_nonvanishing_triple p q r h t₀) p q r h
  · have hinv : ((9 * γ / 40) ^ 2000)⁻¹ = (40 / (9 * γ)) ^ 2000 := by
      rw [← inv_pow, inv_div]
    rw [hinv, Real.log_pow, Real.log_pow]
    push_cast
    linarith [hμ]
  · intro t
    obtain ⟨_, _, _, h1pos, h1le, _, _⟩ := rhinLiteFD_spec t
    exact hL t _ h1pos h1le
  · intro t
    obtain ⟨_, _, _, _, _, h2pos, h2le⟩ := rhinLiteFD_spec t
    exact hL t _ h2pos h2le
  · intro t
    obtain ⟨hBpos, _, hBle, _⟩ := rhinLiteFD_spec t
    have hB0 : (0 : ℝ) < rhinLiteB t := by exact_mod_cast hBpos
    rw [abs_of_pos hB0]
    calc (rhinLiteB t : ℝ) ≤ (Nat.lcmUpto (rhinLiteEvenIndex t) : ℝ) * 18 ^ rhinLiteEvenIndex t :=
          hBle
      _ ≤ (C₁ * γ ^ rhinLiteEvenIndex t) * 18 ^ rhinLiteEvenIndex t :=
          mul_le_mul_of_nonneg_right (hlcm t) (pow_pos (by norm_num) _).le
      _ = C₁ * ((18 * γ) ^ 2000) ^ t := by
          rw [hidx t, ← pow_mul, mul_assoc, ← mul_pow, show γ * (18 : ℝ) = 18 * γ by ring]

/-- **Sanity instantiation**: the proved `(22/5)^N` majorant recovers the exponent `436` of
`rhinLiteLIMeasure_explicit` (same constant `(396/5)^6000·6^436`). -/
theorem rhinLite_measure_436 (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * 1 * ((18 * (22 / 5 : ℝ)) ^ 2000) ^ (2 + 1) * (6 * 1) ^ (436 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (436 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  refine rhinLite_measure_of_lcm_bound 1 (22 / 5) 436 le_rfl (by norm_num) (by norm_num) ?_ ?_ p q r h
  · intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [rhinLiteEvenIndex_eq, Nat.lcmUpto]
    · rw [one_mul]; exact lcmUpto_even_le_pow t ht
  · have := log_396_5_le_436
    norm_num at this ⊢
    exact this

/-! ### Unconditional: mathlib's Chebyshev bound with the `√N·log N` term absorbed explicitly -/

/-- **An explicit all-`N` denominator bound from mathlib's Chebyshev estimate.**
`lcmUpto N ≤ e^141300 · (401/100)^N` for every `N`.  From
`ψ(N) ≤ N·log 4 + 2√N·log N` (`lcmUpto_log_le_chebyshev`), with `s = √N`:
`4 s log s ≤ 4s(12 log 2 − 1) + s²/1024` (tangent line of `log` at `4096`), `log(401/400) ≥ 1/401`,
and `(1/401 − 1/1024)·s² − 29.2711·s + 141300 ≥ 0` (completed square at `s₀ = 9647`). -/
theorem lcmUpto_le_unconditional (N : ℕ) :
    (Nat.lcmUpto N : ℝ) ≤ Real.exp 141300 * (401 / 100 : ℝ) ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.lcmUpto]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcheb := lcmUpto_log_le_chebyshev N
  set s := Real.sqrt (N : ℝ) with hs
  have hs2 : s * s = N := Real.mul_self_sqrt (by positivity)
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hN1
  have hspos : 0 < s := by linarith
  have hlogN : Real.log (N : ℝ) = 2 * Real.log s := by
    rw [← hs2, Real.log_mul hspos.ne' hspos.ne']; ring
  have hlogs : Real.log s ≤ 12 * Real.log 2 + s / 4096 - 1 := by
    have h1 : Real.log s = Real.log 4096 + Real.log (s / 4096) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
    have h2 : Real.log (s / 4096) ≤ s / 4096 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : Real.log 4096 = 12 * Real.log 2 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog401 : Real.log 4 + 1 / 401 ≤ Real.log (401 / 100) := by
    have h1 : Real.log (401 / 100) = Real.log 4 + Real.log (401 / 400) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2 : (1 : ℝ) / 401 ≤ Real.log (401 / 400) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 401 / 400)
      norm_num at this ⊢; linarith
    linarith
  -- `2√N log N = 4 s log s ≤ 29.2711 s + s²/1024`
  have hkey : 2 * s * Real.log (N : ℝ) ≤ 29.2711 * s + s * s / 1024 := by
    rw [hlogN]
    have h1 : 4 * s * Real.log s ≤ 4 * s * (12 * Real.log 2 + s / 4096 - 1) :=
      mul_le_mul_of_nonneg_left hlogs (by positivity)
    have h2 : s * Real.log 2 ≤ s * 0.6931471808 :=
      mul_le_mul_of_nonneg_left hlog2.le hspos.le
    have h3 : 2 * s * (2 * Real.log s) = 4 * s * Real.log s := by ring
    rw [h3]
    linarith
  have hquad : 29.2711 * s + s * s / 1024 ≤ s * s / 401 + 141300 := by
    linarith [sq_nonneg (s - 9647), hspos]
  have hlogle : Real.log (Nat.lcmUpto N : ℝ) ≤ 141300 + N * Real.log (401 / 100) := by
    have h1 : (N : ℝ) * (Real.log 4 + 1 / 401) ≤ (N : ℝ) * Real.log (401 / 100) :=
      mul_le_mul_of_nonneg_left hlog401 (by positivity)
    have hNs : (N : ℝ) = s * s := hs2.symm
    have h2 : Real.log 4 * (N : ℝ) + (N : ℝ) / 401 ≤ (N : ℝ) * Real.log (401 / 100) := by
      linarith
    linarith [hcheb, hkey, hquad, h2, hNs]
  have hpos : (0 : ℝ) < Nat.lcmUpto N := by exact_mod_cast Nat.lcmUpto_pos N
  rw [← Real.exp_log hpos, ← Real.exp_log (show (0 : ℝ) < 401 / 100 by norm_num),
    ← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hlogle

/-- **Unconditional effective measure, exponent `42`.**  No literature input: the Rhin-lite forms
with mathlib's Chebyshev bound give, for all nonzero `(p, q, r)`,
`|p + q·log(3/2) + r·log(4/3)| ≥ c / H^42` with the explicit constant below
(`log(1/c) ≈ 1.92·10⁷`).  The sharp exponent for `γ = 401/100` is `41.6`;
`γ → 4` gives `40.7`, the limit of mathlib's `log 4` Chebyshev constant. -/
theorem rhinLite_measure_unconditional (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * Real.exp 141300 * ((18 * (401 / 100 : ℝ)) ^ 2000) ^ (2 + 1) *
          (6 * Real.exp 141300) ^ (42 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (42 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  refine rhinLite_measure_of_lcm_bound (Real.exp 141300) (401 / 100) 42
    (Real.one_le_exp (by norm_num)) (by norm_num) (by norm_num)
    (fun t => lcmUpto_le_unconditional _) ?_ p q r h
  have hnat : (7218 : ℕ) * 3609 ^ 42 ≤ 100 * 4000 ^ 42 := by norm_num
  have hR : (18 * (401 / 100 : ℝ)) ≤ (40 / (9 * (401 / 100 : ℝ))) ^ (42 : ℕ) := by
    rw [show (18 * (401 / 100 : ℝ)) = 7218 / 100 by norm_num,
      show (40 / (9 * (401 / 100 : ℝ))) = 4000 / 3609 by norm_num, div_pow,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast hnat
  calc Real.log (18 * (401 / 100 : ℝ)) ≤ Real.log ((40 / (9 * (401 / 100 : ℝ))) ^ (42 : ℕ)) :=
        Real.log_le_log (by norm_num) hR
    _ = 42 * Real.log (40 / (9 * (401 / 100 : ℝ))) := by rw [Real.log_pow]; norm_num

/-! ### Conditional on Rosser–Schoenfeld: exponent `8.68` -/

/-- **Literature hypothesis (Rosser–Schoenfeld 1962, Theorem 12).**  `ψ(x) < 1.03883·x` for all
`x > 0`.  J. B. Rosser, L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
Illinois J. Math. 6 (1962) 64–94, Theorem 12.  Transcribed with `≤` (weaker than the source's
`<`).  Cross-check: PrimeNumberTheoremAnd states the same theorem as `RS_prime.theorem_12`
(`ψ x < c₀ * x`, `c₀ = 1.03883`, `0 < x`), currently a `sorry` there. -/
def RosserSchoenfeldPsi : Prop := ∀ x : ℝ, 0 < x → Chebyshev.psi x ≤ 1.03883 * x

theorem lcmUpto_le_of_RS (hRS : RosserSchoenfeldPsi) (N : ℕ) :
    (Nat.lcmUpto N : ℝ) ≤ 1 * Real.exp 1.03883 ^ N := by
  rw [one_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.lcmUpto]
  have h := hRS N (by exact_mod_cast hN)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  have hpos : (0 : ℝ) < Nat.lcmUpto N := by exact_mod_cast Nat.lcmUpto_pos N
  rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Six verified digits of `log 5` from below (series of `log(4/5)` in `1/5`). -/
theorem log_five_gt : (1609437 : ℝ) / 10 ^ 6 < Real.log 5 := by
  have habs : |(1:ℝ)/5| = 1/5 := by rw [abs_of_pos]; norm_num
  have h := Real.abs_log_sub_add_sum_range_le (x := (1:ℝ)/5) (by rw [habs]; norm_num) 12
  rw [habs, show (1:ℝ) - 1/5 = 4/5 by norm_num,
    show Real.log ((4:ℝ)/5) = 2 * Real.log 2 - Real.log 5 by
      rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2 ^ (2:ℕ) by norm_num,
        Real.log_pow]; push_cast; ring, abs_le] at h
  have hsum : (2231435 : ℝ) / 10 ^ 7 < ∑ i ∈ Finset.range 12, ((1:ℝ)/5) ^ (i + 1) / (i + 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hrem : ((1:ℝ)/5) ^ (12 + 1) / (1 - 1/5) ≤ 1 / 10 ^ 8 := by norm_num
  have h2 := FirstCrossing.log_two_bounds.1
  linarith [h.1, h.2]

/-- **Effective measure, exponent `8.68`, conditional on Rosser–Schoenfeld.**  With
`lcmUpto N ≤ e^(1.03883 N)` the Rhin-lite exponent is
`(log 18 + 1.03883)/(log(40/9) − 1.03883) = 8.6771…`. -/
theorem rhinLite_measure_RS (hRS : RosserSchoenfeldPsi) (p q r : ℤ)
    (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * 1 * ((18 * Real.exp 1.03883) ^ 2000) ^ (2 + 1) * (6 * 1) ^ (8.68 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (8.68 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hl2 := FirstCrossing.log_two_bounds.1
  have hl3 := FirstCrossing.log_three_bounds.2
  have hl5 := log_five_gt
  have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring
  have h409 : Real.log (40 / 9) = 3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (40 : ℝ) = 2 ^ (3 : ℕ) * 5 by norm_num, show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have hexp : Real.exp 1.03883 < 40 / 9 := by
    rw [← Real.lt_log_iff_exp_lt (by norm_num), h409]; linarith
  refine rhinLite_measure_of_lcm_bound 1 (Real.exp 1.03883) 8.68 le_rfl ?_ (by linarith)
    (fun t => lcmUpto_le_of_RS hRS _) ?_ p q r h
  · have := Real.one_le_exp (show (0 : ℝ) ≤ 1.03883 by norm_num); linarith
  · rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, h18]
    have h40 : Real.log 40 = 3 * Real.log 2 + Real.log 5 := by
      rw [show (40 : ℝ) = 2 ^ (3 : ℕ) * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    rw [h40, h9]
    linarith

/-! ### Unconditional, Chebyshev's elementary constant: exponent `10.39` -/

/-- **Unconditional effective measure, exponent `10.39`.**  The Rhin-lite forms with Chebyshev's
1852 bound `lcmUpto N ≤ e^330034·(e^(33.2/30))^N` (`ChebyshevElem.lcmUpto_le_elementary`, proved
here from Legendre's formula and Stirling) give, for all nonzero `(p, q, r)`,
`|p + q·log(3/2) + r·log(4/3)| ≥ c / H^10.39` with the explicit constant below.  The sharp exponent
for `log γ = 33.2/30` is `10.3823`. -/
theorem rhinLite_measure_elementary (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * Real.exp 330034 * ((18 * Real.exp (33.2 / 30)) ^ 2000) ^ (2 + 1) *
          (6 * Real.exp 330034) ^ (10.39 : ℝ))
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ (10.39 : ℝ)
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  have hl2 := FirstCrossing.log_two_bounds.1
  have hl3 := FirstCrossing.log_three_bounds.2
  have hl5 := log_five_gt
  have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring
  have h409 : Real.log (40 / 9) = 3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (40 : ℝ) = 2 ^ (3 : ℕ) * 5 by norm_num, show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have hexp : Real.exp (33.2 / 30) < 40 / 9 := by
    rw [← Real.lt_log_iff_exp_lt (by norm_num), h409]; linarith
  refine rhinLite_measure_of_lcm_bound (Real.exp 330034) (Real.exp (33.2 / 30)) 10.39
    (Real.one_le_exp (by norm_num)) ?_ (by linarith)
    (fun t => ChebyshevElem.lcmUpto_le_elementary _) ?_ p q r h
  · have := Real.one_le_exp (show (0 : ℝ) ≤ 33.2 / 30 by norm_num); linarith
  · rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, h18]
    have h40 : Real.log 40 = 3 * Real.log 2 + Real.log 5 := by
      rw [show (40 : ℝ) = 2 ^ (3 : ℕ) * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    rw [h40, h9]
    linarith

/-! ### The target notion -/

/-- **An effective-shaped linear-independence measure** of `{1, log(3/2), log(4/3)}` with
exponent `μ`: a positive constant `c` with `c / H^μ ≤ |p + q·log(3/2) + r·log(4/3)|` for all
nonzero integer `(p, q, r)`, `H = max(|p|,|q|,|r|)`.  (The proofs below exhibit `c` explicitly;
the `Prop` only records the exponent.)  Equivalent, up to the constant, to a measure for
`{1, log 2, log 3}`, since `(m−2k)·log(3/2) + (m−k)·log(4/3) = m·log 2 − k·log 3`. -/
def EffectiveTwoLogMeasure (μ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p q r : ℤ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) →
    c / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ μ
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)|

/-- A measure with exponent `μ` is a measure with any larger exponent (`H ≥ 1`). -/
theorem EffectiveTwoLogMeasure.mono {μ μ' : ℝ} (h : EffectiveTwoLogMeasure μ) (hμ : μ ≤ μ') :
    EffectiveTwoLogMeasure μ' := by
  obtain ⟨c, hc, hm⟩ := h
  refine ⟨c, hc, fun p q r hpqr => le_trans ?_ (hm p q r hpqr)⟩
  set H := max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)
  have hH1 : 1 ≤ H := by
    rcases hpqr with hp | hq | hr
    · exact le_trans (by exact_mod_cast Int.one_le_abs hp) (le_max_left _ _)
    · exact le_trans (by exact_mod_cast Int.one_le_abs hq)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by exact_mod_cast Int.one_le_abs hr)
        (le_trans (le_max_right _ _) (le_max_right _ _))
  apply div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos (by linarith) _)
  exact Real.rpow_le_rpow_of_exponent_le hH1 hμ

/-- **Unconditional: exponent `10.39`** (`rhinLite_measure_elementary`). -/
theorem effectiveTwoLogMeasure_elementary : EffectiveTwoLogMeasure 10.39 :=
  ⟨_, by positivity, rhinLite_measure_elementary⟩

/-- **Conditional on Rosser–Schoenfeld: exponent `8.68`** (`rhinLite_measure_RS`). -/
theorem effectiveTwoLogMeasure_of_RS (hRS : RosserSchoenfeldPsi) :
    EffectiveTwoLogMeasure 8.68 :=
  ⟨_, by positivity, rhinLite_measure_RS hRS⟩

/-- **Open question: reach Rhin's asymptotic exponent `7.616` with an explicit constant.**
Rhin 1987 proves `|u₀ + u₁ log 2 + u₂ log 3| ≥ H^(−7.616)` only for `H ≥ H₀` with `H₀` "effectively
computable" but not stated.  Numerics in Wu's Theorem-2 framework: the
Rhin-lite polynomial with the prime-number-theorem denominator rate `K = 1` and its *sharp* rates
`τ = 1.50726`, `τ⁽⁰⁾ = 2.88182` has `μ = 7.6526`; Rhin's exact weights give `7.61594`.  So this
question needs either a better kernel or prime savings in the denominator, not only sharper
bookkeeping.  What it would imply: `sep_two_three`-type separations with exponent `< 7.616`. -/
def EffectiveRhinExponent : Prop := EffectiveTwoLogMeasure 7.616

end CollatzMoonshot.FrontA.TwoLog
