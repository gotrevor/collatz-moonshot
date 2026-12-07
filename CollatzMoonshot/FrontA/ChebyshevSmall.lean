/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.ChebyshevElementary

/-!
# Chebyshev's elementary bound with a small constant

`ChebyshevElem.lcmUpto_le_elementary` gives `lcmUpto N ≤ e^330034·e^(1.10667N)`; the whole
constant is the crude base case `n ≤ 1000` (`lcm(1..M) ≤ M^M`) of `log_lcmUpto_thirty_le`.
Here the base case is a computation: `lcm(1..30n) ≤ 2^(47n)` for `n ≤ 1000` (`native_decide`;
`47 log 2 = 32.58 ≤ 33.2`, numerical margin `≥ e^4`).  The induction step is unchanged and closes
with additive constant `0`, because `27.639 + 33.2/6 = 33.172 < 33.2` and the rounding loss
`33.2·5/6 = 27.67` is absorbed for `n > 1000`.  Result: `lcmUpto N ≤ e^33·e^(1.10667N)`.
-/

namespace CollatzMoonshot.FrontA.ChebyshevElem

open Nat Finset

/-- **The base case, by computation:** `lcm(1..30n) ≤ 2^(47n)` for `n ≤ 1000`. -/
theorem lcm_base_cert : ∀ n < 1001, lcmUpto (30 * n) ≤ 2 ^ (47 * n) := by native_decide

/-- `47·log 2 ≤ 33.2`. -/
theorem forty_seven_log_two_le : 47 * Real.log 2 ≤ 33.2 := by
  have := Real.log_two_lt_d9
  linarith

/-- **Chebyshev's bound with additive constant `0`:** `log lcm(1..30n) ≤ 33.2·n` for all `n`. -/
theorem log_lcmUpto_thirty_le_small (n : ℕ) :
    Real.log (lcmUpto (30 * n) : ℝ) ≤ 33.2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases le_or_gt n 1000 with hsmall | hbig
  · have hc := lcm_base_cert n (by omega)
    have hpos : (0 : ℝ) < (lcmUpto (30 * n) : ℝ) := by exact_mod_cast lcmUpto_pos _
    have hcR : (lcmUpto (30 * n) : ℝ) ≤ (2 : ℝ) ^ (47 * n) := by exact_mod_cast hc
    have hlog := Real.log_le_log hpos hcR
    rw [Real.log_pow] at hlog
    have h47 := forty_seven_log_two_le
    have hn0 : (0 : ℝ) ≤ n := by positivity
    push_cast at hlog
    nlinarith
  · set m := (n + 5) / 6 with hm
    have hmn : m < n := by omega
    have h5m : 5 * n ≤ 30 * m := by omega
    have h6m : 6 * m ≤ n + 5 := by omega
    have hstep := log_lcm_step n (by omega)
    have hmono : (lcmUpto (5 * n) : ℝ) ≤ (lcmUpto (30 * m) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto h5m)
    have hlogmono := Real.log_le_log (by exact_mod_cast lcmUpto_pos _) hmono
    have hih := ih m hmn
    have h6mR : 6 * (m : ℝ) ≤ n + 5 := by exact_mod_cast h6m
    have hnR : (1001 : ℝ) ≤ n := by exact_mod_cast hbig
    linarith

/-- **Unconditional explicit denominator bound with a small constant:**
`lcmUpto N ≤ e^33 · (e^(33.2/30))^N` for every `N`. -/
theorem lcmUpto_le_small (N : ℕ) :
    (lcmUpto N : ℝ) ≤ Real.exp 33 * Real.exp (33.2 / 30) ^ N := by
  set n := (N + 29) / 30 with hn
  have hN : N ≤ 30 * n := by omega
  have hN' : 30 * n ≤ N + 29 := by omega
  have hmono : (lcmUpto N : ℝ) ≤ (lcmUpto (30 * n) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto hN)
  have hpos : (0 : ℝ) < (lcmUpto N : ℝ) := by exact_mod_cast lcmUpto_pos _
  have hlog := (Real.log_le_log hpos hmono).trans (log_lcmUpto_thirty_le_small n)
  have hnR : 30 * (n : ℝ) ≤ N + 29 := by exact_mod_cast hN'
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  linarith

end CollatzMoonshot.FrontA.ChebyshevElem
