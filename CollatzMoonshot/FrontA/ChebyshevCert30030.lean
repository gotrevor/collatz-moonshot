/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.ChebyshevCert

/-!
# An elementary `lcm(1..N) ≤ e^(1.057 N)`, from a period-30030 Chebyshev-type certificate

The weight vector below (47 divisors of `30030 = 2·3·5·7·11·13`, weights in thirds, `D = 3`) was
found offline by linear programming over Chebyshev-type ratios: `F(y) = Σ aᵢ⌊y/nᵢ⌋` is `≥ 0` everywhere and `≥ 3` on `[1, 15)`, and
`A = −Σ aᵢ log nᵢ / (3 nᵢ) = 0.98542…`, so the rate is `A·15/14 = 1.05581…`
(Chebyshev 1852: `1.10555`).  Everything is checked here: the period check and the
`G±` comparison by `native_decide`, the base range `lcm(1..M) < 2^⌊1.5249 M⌋` for
`M ≤ 500000` by a running `native_decide` computation, and the induction by
`ChebyshevCert.Cert.log_lcm_le`.

**Result: `lcmUpto_le_1057 : lcm(1..N) ≤ e^(1.057 N)` for every `N`, no hypothesis.**
-/

namespace CollatzMoonshot.FrontA.ChebyshevCert

open Nat Finset

/-- Divisors of the certificate (a list: `![…]` access is exponential in the index under
evaluation, since `Fin.cases` goes through `Fin.induction`). -/
def cert30030N : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 30, 35, 65, 66, 70, 77, 78, 130, 143, 195, 210, 231, 273, 385, 390, 455, 462, 546, 715, 770, 858, 910, 1001, 1155, 1365, 1430, 2002, 2145, 2310, 2730, 3003, 4290, 5005, 6006, 10010, 15015, 30030]

/-- Weights of the certificate (in thirds). -/
def cert30030A : List ℤ := [3, -3, -3, -3, 3, -3, 3, -3, -3, 3, -3, 3, 4, 2, -6, 1, 2, -3, 3, -2, 2, -1, 1, -2, 2, 1, -1, -2, -2, 1, -3, 3, -3, 2, -3, 1, -1, 4, -5, -1, 3, -1, 1, -2, -1, -3, -6]

/-- The period-30030 certificate (`x0 = 15`, `D = 3`). -/
def cert30030 : Cert 47 where
  n := fun i => cert30030N.getD i.val 1
  a := fun i => cert30030A.getD i.val 0
  L := 30030
  x0 := 15
  D := 3

theorem cert30030_ok : cert30030.Ok := by native_decide

theorem cert30030_G :
    cert30030.Gm ^ 1 * 10 ^ (10 * 88777) ≤ cert30030.Gp ^ 1 * 27182818283 ^ 88777 := by
  native_decide

theorem cert30030_base : Cert.baseGo 15249 10000 500000 1 1 = true := by native_decide

theorem cert30030_ap : ∑ i, cert30030.ap i = 48 := by native_decide

theorem cert30030_am : ∑ i, cert30030.am i = 69 := by native_decide

theorem cert30030_L : cert30030.L = 30030 := rfl
theorem cert30030_x0 : cert30030.x0 = 15 := rfl
theorem cert30030_D : cert30030.D = 3 := rfl

/-- `log 500000 ≤ 14`. -/
theorem log_500000_le : Real.log (500000 : ℝ) ≤ 14 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have h14 : (2.7182818283 : ℝ) ^ 14 ≤ Real.exp 1 ^ 14 :=
    pow_le_pow_left₀ (by norm_num) he.le 14
  rw [Real.exp_one_pow] at h14
  push_cast at h14
  have : (500000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 14 := by norm_num
  linarith

theorem uv_log_two_le : ((15249 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) * Real.log 2 ≤ 1.057 := by
  have := Real.log_two_lt_d9
  push_cast
  linarith

/-- **Elementary Chebyshev-type bound:** `log lcm(1..M) ≤ 1.057·M` for every `M`. -/
theorem log_lcmUpto_le_1057 (M : ℕ) : Real.log (lcmUpto M : ℝ) ≤ 1.057 * M := by
  have hβ := cert30030.sum_beta_eq 48 69 cert30030_ap cert30030_am
  have hγ := cert30030.sum_gamma_eq 48 cert30030_ap
  refine Cert.log_lcm_le cert30030 cert30030_ok (by rw [cert30030_x0]; norm_num)
    (by rw [cert30030_D]; norm_num) 88777 1 one_pos cert30030_G 1.057 (by norm_num) 500000
    (by rw [cert30030_L]; norm_num)
    (Cert.base_of_go 15249 10000 500000 cert30030_base 1.057 uv_log_two_le) ?_ ?_ M
  · rw [hβ, cert30030_D, cert30030_x0, cert30030_L]
    norm_num
  · rw [hβ, hγ, cert30030_D, cert30030_x0, cert30030_L]
    have hl := log_500000_le
    have hl0 : 0 ≤ Real.log (500000 : ℝ) := Real.log_nonneg (by norm_num)
    push_cast
    nlinarith

/-- **`lcm(1..N) ≤ e^(1.057 N)` for every `N`, unconditionally** (constant `1`). -/
theorem lcmUpto_le_1057 (N : ℕ) : (lcmUpto N : ℝ) ≤ 1 * Real.exp 1.057 ^ N := by
  rw [one_mul, ← Real.exp_nat_mul]
  have hpos : (0 : ℝ) < (lcmUpto N : ℝ) := by exact_mod_cast lcmUpto_pos _
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  have := log_lcmUpto_le_1057 N
  linarith

end CollatzMoonshot.FrontA.ChebyshevCert
