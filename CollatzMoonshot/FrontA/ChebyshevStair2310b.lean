/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.ChebyshevStair

/-!
# `lcm(1..N) ≤ e^(1.043 N)` from period-2310 staircase certificates with steps up to 120

Instance of `ChebyshevStair.log_lcm_stair`: LP data computed offline
(upper fixed point `g = 1.0425437`), made exact by a generator script that also writes the
proof below.  Upper certificate: weights in 33rds on 32 divisors of 2310, `U` steps at
`6, 10, 12, 15, 21, 22, 28, 33, 35, 36, 45, 66, 77, 78, 88, 96, 99, 100, 120, 2310`, `E` steps at
`13, 17, 19, 23, 37, 47, 79, 107`.  Base range `M ≤ 2·10⁶` by a running computation (`baseGo3`).

Chebyshev 1852: `1.10555`; simple period-30030 certificate: `1.057`; period 2310 with steps
≤ 40: `1.0496`.
-/

namespace CollatzMoonshot.FrontA.ChebyshevCert

open Nat Finset

-- generated data
def S2310bUpN : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 21, 22, 30, 33, 35, 42, 55, 66, 70, 77, 105, 110, 154, 165, 210, 231, 330, 385, 462, 770, 1155, 2310]
def S2310bUpA : List ℤ := [33, -33, -33, -33, 32, -33, 29, -33, 25, 5, 4, 12, -33, -5, -1, -28, 9, -7, -20, -13, -7, -16, 8, -1, 37, -10, 22, 7, 16, -2, 6, -44]
def S2310bUp : Cert 32 where
  n := fun i => S2310bUpN.getD i.val 1
  a := fun i => S2310bUpA.getD i.val 0
  L := 2310
  x0 := 1
  D := 33

def S2310bUY : List ℕ := [6, 10, 12, 15, 21, 22, 28, 33, 35, 36, 45, 66, 77, 78, 88, 96, 99, 100, 120, 2310]
def S2310bUM : List ℕ := [1, 4, 1, 28, 29, 21, 8, 5, 34, 1, 16, 30, 9, 1, 21, 1, 13, 4, 34, 1]
def S2310bU : Stair 20 where
  Y := fun j => S2310bUY.getD j.val 2
  m := fun j => S2310bUM.getD j.val 0

def S2310bEY : List ℕ := [13, 17, 19, 23, 37, 47, 79, 107]
def S2310bEM : List ℕ := [25, 32, 29, 32, 29, 28, 29, 25]
def S2310bE : Stair 8 where
  Y := fun j => S2310bEY.getD j.val 2
  m := fun j => S2310bEM.getD j.val 0

def S2310bLoN : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 14, 30, 42, 70, 2310]
def S2310bLoA : List ℤ := [1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 1]
def S2310bLo : Cert 13 where
  n := fun i => S2310bLoN.getD i.val 1
  a := fun i => S2310bLoA.getD i.val 0
  L := 2310
  x0 := 1
  D := 1

def S2310bU2Y : List ℕ := [13, 17, 19, 29, 41, 53, 73, 83, 103]
def S2310bU2M : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1]
def S2310bU2 : Stair 9 where
  Y := fun j => S2310bU2Y.getD j.val 2
  m := fun j => S2310bU2M.getD j.val 0

def S2310bE2Y : List ℕ := [15, 21, 33, 44, 63, 75, 84]
def S2310bE2M : List ℕ := [1, 1, 1, 1, 1, 1, 1]
def S2310bE2 : Stair 7 where
  Y := fun j => S2310bE2Y.getD j.val 2
  m := fun j => S2310bE2M.getD j.val 0


theorem S2310b_up_ok : S2310bUp.UpOk S2310bU S2310bE 2310 := by native_decide
theorem S2310b_lo_ok : S2310bLo.LoOk S2310bU2 S2310bE2 103 := by native_decide
theorem S2310b_Gu : S2310bUp.Gm ^ 40 * 10 ^ (10 * 3185428) ≤ S2310bUp.Gp ^ 40 * 27182818283 ^ 3185428 := by
  native_decide
theorem S2310b_Gl : S2310bLo.Gp ^ 40 * 27182818286 ^ 99140 ≤ S2310bLo.Gm ^ 40 * 10 ^ (10 * 99140) := by
  native_decide
theorem S2310b_base : baseGo3 150472 100000 138154 100000 4 2000000 1 1 = true := by native_decide
theorem S2310b_SU : S2310bU.Sq = (57171383 / 7207200 : ℚ) := by native_decide
theorem S2310b_SE : S2310bE.Sq = (12355738576417 / 1419659397559 : ℚ) := by native_decide
theorem S2310b_SU2 : S2310bU2.Sq = (49800836978437 / 165136005837491 : ℚ) := by native_decide
theorem S2310b_SE2 : S2310bE2.Sq = (3611 / 17325 : ℚ) := by native_decide
theorem S2310b_totE : S2310bE.tot = 229 := by native_decide
theorem S2310b_totE2 : S2310bE2.tot = 7 := by native_decide
theorem S2310b_apu : ∑ i, S2310bUp.ap i = 245 := by native_decide
theorem S2310b_amu : ∑ i, S2310bUp.am i = 352 := by native_decide
theorem S2310b_apl : ∑ i, S2310bLo.ap i = 5 := by native_decide
theorem S2310b_aml : ∑ i, S2310bLo.am i = 8 := by native_decide

theorem S2310b_log_M0 : Real.log (2000000 : ℝ) ≤ 15 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have h : (2.7182818283 : ℝ) ^ 15 ≤ Real.exp 1 ^ 15 :=
    pow_le_pow_left₀ (by norm_num) he.le 15
  rw [Real.exp_one_pow] at h
  push_cast at h
  have : (2000000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 15 := by norm_num
  linarith

/-- **Two-sided elementary Chebyshev bound** from the staircase certificates:
`0.9576·M − 4.44 ≤ log lcm(1..M) ≤ 1.043·M` for every `M`. -/
theorem log_lcmUpto_S2310b (M : ℕ) :
    Real.log (lcmUpto M : ℝ) ≤ 1.043 * M ∧ 0.9576 * M - 4.44 ≤ Real.log (lcmUpto M : ℝ) := by
  have hβu : ∑ i, ((S2310bUp.ap i : ℝ) / 2 + S2310bUp.am i) = (245 : ℝ) / 2 + 352 :=
    S2310bUp.sum_beta_eq 245 352 S2310b_apu S2310b_amu
  have hγu : ∑ i, (S2310bUp.ap i : ℝ) = 245 := S2310bUp.sum_gamma_eq 245 S2310b_apu
  have hapl : ∑ i, (S2310bLo.ap i : ℝ) = 5 := by exact_mod_cast S2310b_apl
  have haml : ∑ i, (S2310bLo.am i : ℝ) = 8 := by exact_mod_cast S2310b_aml
  have hβl : ∑ i, ((S2310bLo.ap i : ℝ) + S2310bLo.am i / 2) = 5 + 8 / 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hapl, haml]
  have hSU : ((S2310bU.Sq : ℚ) : ℝ) = ((57171383 : ℝ) / 7207200) := by rw [S2310b_SU]; push_cast; norm_num
  have hSE : ((S2310bE.Sq : ℚ) : ℝ) = ((12355738576417 : ℝ) / 1419659397559) := by rw [S2310b_SE]; push_cast; norm_num
  have hSU2 : ((S2310bU2.Sq : ℚ) : ℝ) = ((49800836978437 : ℝ) / 165136005837491) := by rw [S2310b_SU2]; push_cast; norm_num
  have hSE2 : ((S2310bE2.Sq : ℚ) : ℝ) = ((3611 : ℝ) / 17325) := by rw [S2310b_SE2]; push_cast; norm_num
  have htE : ((S2310bE.tot : ℕ) : ℝ) = 229 := by exact_mod_cast S2310b_totE
  have htE2 : ((S2310bE2.tot : ℕ) : ℝ) = 7 := by exact_mod_cast S2310b_totE2
  have hDu : S2310bUp.D = 33 := rfl
  have hDl : S2310bLo.D = 1 := rfl
  have hLu : S2310bUp.L = 2310 := rfl
  have hLl : S2310bLo.L = 2310 := rfl
  have hl := S2310b_log_M0
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  refine log_lcm_stair S2310bUp S2310bU S2310bE 2310 S2310b_up_ok S2310bLo S2310bU2 S2310bE2 103 S2310b_lo_ok
    3185428 40 (by norm_num) S2310b_Gu 99140 40 (by norm_num) S2310b_Gl 1.043 0.9576 4.44
    (by norm_num) (by norm_num) (by norm_num) (by rw [hDu]; norm_num) (by rw [hDl]; norm_num)
    2000000 (by rw [hLu]; norm_num) (by rw [hLl]; norm_num)
    (base3_of_go 150472 100000 138154 100000 4 2000000 (by norm_num) S2310b_base 1.043 0.9576 4.44
      (by norm_num) (by push_cast; nlinarith) (by push_cast; nlinarith) (by push_cast; nlinarith))
    ?_ ?_ ?_ ?_ M
  · rw [hβu, hDu, hLu, hSU, hSE]; norm_num
  · rw [hβu, hγu, htE, hDu, hLu, hSU, hSE]; push_cast; nlinarith
  · rw [hβl, hDl, hLl, hSU2, hSE2]; norm_num
  · rw [hβl, haml, htE2, hDl, hLl, hSU2, hSE2]; push_cast; nlinarith

/-- **`lcm(1..N) ≤ e^(1.043 N)` for every `N`, unconditionally.** -/
theorem lcmUpto_le_S2310b (N : ℕ) : (lcmUpto N : ℝ) ≤ 1 * Real.exp 1.043 ^ N := by
  rw [one_mul, ← Real.exp_nat_mul]
  have hpos : (0 : ℝ) < (lcmUpto N : ℝ) := by exact_mod_cast lcmUpto_pos _
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  have := (log_lcmUpto_S2310b N).1
  linarith

end CollatzMoonshot.FrontA.ChebyshevCert
