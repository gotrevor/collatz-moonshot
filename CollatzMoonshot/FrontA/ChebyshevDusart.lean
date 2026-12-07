/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.ChebyshevStair

/-!
# `lcm(1..N) ≤ e^80·e^(1.0016N)` from an explicit `ψ` bound above `e^14`

An input to the exponent-`15/2` measure (`TwoLogEightSevenFive`).
Above `e^14` the input is the hypothesis `ψ(x) ≤ 1.0016x` (`TwoLogDusart.PsiRateE14`, implied by
Büthe 2018 and BKLNW 2021, `TwoLogDusart.psiRateE14_of_buthe_bklnw`).  Below `e^14 < 1202605` a running `native_decide` check
(`dusart_base`) gives `⌊log₂ lcm(1..m)⌋ < ⌊1.445m⌋ + 115`, so
`log lcm(1..m) < (1.445m + 115)·log 2 ≤ 1.0016m + 80` (`1.445·log 2 ≤ 1.0015977`,
`115·log 2 ≤ 79.712`).  An independent numerical check gives minimum slack two
bits, at `m = 59797`; the true maximum of `ψ(m) − 1.0016m` below `e^14` is `77.89`
(`m = 59753`).

* `baseGoC`, `baseGoC_spec`, `baseC_of_go` — running upper check with an additive constant;
* `dusart_base` — the check to `1202604`;
* `exp_fourteen_lt` — `e^14 < 1202605` (from `e < 2.7182818286`);
* `log_lcmUpto_le_of_psiRate`, `lcmUpto_le_of_psiRate` — the bound for every `N`.
-/

namespace CollatzMoonshot.FrontA.ChebyshevCert

open Nat

/-- Running upper check with an additive constant: `⌊log₂ lcm(1..m)⌋ < ⌊m u / v⌋ + w`. -/
def baseGoC (u v w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, acc, m =>
    let acc' := Nat.lcm acc m
    if acc'.log2 < m * u / v + w then baseGoC u v w f acc' (m + 1) else false

theorem baseGoC_spec (u v w : ℕ) : ∀ f m,
    baseGoC u v w f (lcmUpto m) (m + 1) = true →
    ∀ j, m < j → j ≤ m + f → lcmUpto j < 2 ^ (j * u / v + w) := by
  intro f
  induction f with
  | zero => intro m _ j h1 h2; omega
  | succ f ih =>
    intro m hgo j h1 h2
    simp only [baseGoC] at hgo
    rw [← Cert.lcmUpto_succ] at hgo
    by_cases hc : (lcmUpto (m + 1)).log2 < (m + 1) * u / v + w
    · rw [if_pos hc] at hgo
      rcases Nat.lt_or_ge (m + 1) j with hj | hj
      · exact ih (m + 1) hgo j hj (by omega)
      · rw [show j = m + 1 by omega]
        exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) hc)
    · rw [if_neg hc] at hgo; exact absurd hgo (by simp)

/-- `log lcm(1..M) ≤ C + g·M` for `M ≤ M₀` from a successful run, when `(u/v) log 2 ≤ g` and
`w log 2 ≤ C`. -/
theorem baseC_of_go (u v w M₀ : ℕ) (hgo : baseGoC u v w M₀ 1 1 = true) (g C : ℝ)
    (hg : (u : ℝ) / v * Real.log 2 ≤ g) (hC : (w : ℝ) * Real.log 2 ≤ C) (hC0 : 0 ≤ C) :
    ∀ M ≤ M₀, Real.log (lcmUpto M : ℝ) ≤ C + g * M := by
  intro M hM
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp only [lcmUpto, Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by norm_num),
      Finset.lcm_empty, Nat.cast_one, Real.log_one, Nat.cast_zero, mul_zero, add_zero]
    exact hC0
  have h0 : lcmUpto 0 = 1 := by simp [lcmUpto]
  have hspec := baseGoC_spec u v w M₀ 0 (by rw [h0]; exact hgo) M hMpos (by omega)
  have hpos : (0 : ℝ) < (lcmUpto M : ℝ) := by exact_mod_cast lcmUpto_pos _
  have hMR : (0 : ℝ) ≤ M := by positivity
  have hR : (lcmUpto M : ℝ) ≤ (2 : ℝ) ^ (M * u / v + w) := by exact_mod_cast hspec.le
  have hl := Real.log_le_log hpos hR
  rw [Real.log_pow] at hl
  have hfl : ((M * u / v : ℕ) : ℝ) ≤ (M : ℝ) * u / v := by
    have := Nat.cast_div_le (α := ℝ) (m := M * u) (n := v)
    push_cast at this; exact this
  push_cast at hl
  calc Real.log (lcmUpto M : ℝ) ≤ (((M * u / v : ℕ) : ℝ) + w) * Real.log 2 := hl
    _ ≤ ((M : ℝ) * u / v + w) * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ hl2.le; linarith
    _ = M * ((u : ℝ) / v * Real.log 2) + w * Real.log 2 := by ring
    _ ≤ M * g + C := add_le_add (mul_le_mul_of_nonneg_left hg hMR) hC
    _ = C + g * M := by ring

/-- The running check below `e^14`. -/
theorem dusart_base : baseGoC 1445 1000 115 1202604 1 1 = true := by native_decide

/-- `e^14 < 1202605`. -/
theorem exp_fourteen_lt : Real.exp 14 < 1202605 := by
  have h := Real.exp_one_lt_d9
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h14 : Real.exp 14 = Real.exp 1 ^ 14 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h14]
  calc Real.exp 1 ^ 14 ≤ (2.7182818286 : ℝ) ^ 14 := pow_le_pow_left₀ h0 h.le 14
    _ < 1202605 := by norm_num

/-- **`log lcm(1..N) ≤ 80 + 1.0016·N` for every `N`**, given `ψ(x) ≤ 1.0016x` for `x ≥ e^14`. -/
theorem log_lcmUpto_le_of_psiRate
    (hP : ∀ x : ℝ, Real.exp 14 ≤ x → Chebyshev.psi x ≤ 1.0016 * x) (N : ℕ) :
    Real.log (lcmUpto N : ℝ) ≤ 80 + 1.0016 * N := by
  rcases le_or_gt (Real.exp 14) (N : ℝ) with hN | hN
  · have h := hP N hN
    rw [Chebyshev.psi_eq_log_lcmUpto] at h
    linarith
  · have hN' : N ≤ 1202604 := by
      have : (N : ℝ) < 1202605 := lt_trans hN exp_fourteen_lt
      have : N < 1202605 := by exact_mod_cast this
      omega
    have hl2 := Real.log_two_lt_d9
    exact baseC_of_go 1445 1000 115 1202604 dusart_base 1.0016 80
      (by push_cast; nlinarith) (by push_cast; nlinarith) (by norm_num) N hN'

/-- **`lcm(1..N) ≤ e^80·e^(1.0016)^N` for every `N`**, given `ψ(x) ≤ 1.0016x` for `x ≥ e^14`. -/
theorem lcmUpto_le_of_psiRate
    (hP : ∀ x : ℝ, Real.exp 14 ≤ x → Chebyshev.psi x ≤ 1.0016 * x) (N : ℕ) :
    (lcmUpto N : ℝ) ≤ Real.exp 80 * Real.exp 1.0016 ^ N := by
  have hpos : (0 : ℝ) < (lcmUpto N : ℝ) := by exact_mod_cast lcmUpto_pos _
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  have := log_lcmUpto_le_of_psiRate hP N
  linarith

end CollatzMoonshot.FrontA.ChebyshevCert
