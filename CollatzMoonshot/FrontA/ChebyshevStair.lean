/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.ChebyshevRefined

/-!
# Staircase Chebyshev certificates, with a joint upper/lower induction

`ChebyshevCert` charges the whole deficit `D − F` of a weight vector above its
reach `x0` with one recursive term `ψ(x/x0)`; `ChebyshevRefined` charged it point by point and
lost `(g − g_low)·x/y` per point (numerically no better than Chebyshev's rate).  Here the deficit is
dominated by a **difference of two monotone staircases**

`D·[y ≥ 1] − F(y) ≤ U(y) − E(y)`,  `U(y) = Σ_j m_j [Y_j ≤ y]`,  `E(y) = Σ_j e_j [Z_j ≤ y]`,

so that Legendre's formula gives
`D ψ(x) ≤ T(x) + Σ_j m_j ψ(x/Y_j) − Σ_j e_j ψ(x/Z_j)`: every recursive term is bounded once,
from above (`U`) or from below (`E`), never as a difference.  The rate is
`g = (A − g_low·S_E)/(D − S_U)` (`S_U = Σ m_j/Y_j`), and symmetrically a lower certificate
gives `g_low = (A' − g·S_U')/(D − S_E')`; the two are proved by one strong induction
(`Cert.log_lcm_stair`).

* `Stair`, `Stair.U`, `Stair.P`, `Stair.factorization_P` — staircases and their lcm products;
* `Cert.UpOk`/`Cert.LoOk` — finite checks over `[1, T + L)` (`up_floor`, `lo_floor`: all `y`);
* `Cert.up_dvd`, `Cert.lo_dvd` — the Legendre divisibilities; `up_log_step`, `lo_log_step`;
* `Cert.log_lcm_stair` — the joint induction.

Numerics (joint Dinkelbach LP, computed offline): period 30 already gives
`1.07658` (Chebyshev's own weights, `U = 1_{≥6} + 1_{≥10}`, `E = 1_{≥7}`); period 210 gives
`g = 1.05523`, `g_low = 0.94330` (the simple period-30030 certificate of `ChebyshevCert30030`: `1.05581`).
-/

namespace CollatzMoonshot.FrontA.ChebyshevCert

open Nat Finset

/-- A staircase `U(y) = Σ_j m_j·[Y_j ≤ y]`. -/
structure Stair (J : ℕ) where
  Y : Fin J → ℕ
  m : Fin J → ℕ

namespace Stair

variable {J : ℕ} (s : Stair J)

/-- The staircase value. -/
def U (y : ℕ) : ℕ := ∑ j, if s.Y j ≤ y then s.m j else 0

/-- The lcm product `∏_j lcm(1..⌊M/Y_j⌋)^{m_j}`. -/
def P (M : ℕ) : ℕ := ∏ j, lcmUpto (M / s.Y j) ^ s.m j

/-- The cost `Σ_j m_j / Y_j`, as a rational (decidable). -/
def Sq : ℚ := ∑ j, (s.m j : ℚ) / s.Y j

/-- Total height `Σ_j m_j`. -/
def tot : ℕ := ∑ j, s.m j

theorem P_pos (M : ℕ) : 0 < s.P M :=
  Finset.prod_pos fun _ _ => pow_pos (lcmUpto_pos _) _

theorem U_zero (hY : ∀ j, 1 ≤ s.Y j) : s.U 0 = 0 := by
  unfold U
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg (by have := hY j; omega)]

theorem U_const {T : ℕ} (hT : ∀ j, s.Y j ≤ T) {y : ℕ} (hy : T ≤ y) : s.U y = s.tot := by
  unfold U tot
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos ((hT j).trans hy)]

theorem factorization_P (hY : ∀ j, 1 ≤ s.Y j) {p : ℕ} (hp : p.Prime) (M b : ℕ)
    (hb : Nat.log p M < b) :
    (s.P M).factorization p = ∑ i ∈ Ico 1 b, s.U (M / p ^ i) := by
  have hp1 := hp.one_lt
  unfold P U
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (lcmUpto_ne_zero _))]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, factorization_lcmUpto _ hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlog : Nat.log p (M / s.Y j) < b :=
    lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self _ _)) hb
  rw [← ChebyshevElem.sum_ite_pow_le p (M / s.Y j) b hp1 hlog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : 0 < p ^ i := pow_pos (by omega) i
  have hiff : p ^ i ≤ M / s.Y j ↔ s.Y j ≤ M / p ^ i := by
    rw [Nat.le_div_iff_mul_le (hY j), Nat.le_div_iff_mul_le hpi, mul_comm]
  by_cases h : s.Y j ≤ M / p ^ i
  · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
  · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]

theorem log_P (M : ℕ) :
    Real.log (s.P M : ℝ) = ∑ j, (s.m j : ℝ) * Real.log (lcmUpto (M / s.Y j) : ℝ) := by
  unfold P
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (by exact_mod_cast (lcmUpto_ne_zero _)))]
  simp only [Real.log_pow]

theorem Sq_cast : ((s.Sq : ℚ) : ℝ) = ∑ j, (s.m j : ℝ) / s.Y j := by
  unfold Sq; push_cast; rfl

theorem tot_cast : ((s.tot : ℕ) : ℝ) = ∑ j, (s.m j : ℝ) := by
  unfold tot; push_cast; rfl

/-- **Upper use of a staircase:** `Σ m_j ψ(⌊M/Y_j⌋) ≤ g·S·M` from `ψ(z) ≤ g z` below `M`. -/
theorem sum_up (hY : ∀ j, 2 ≤ s.Y j) (g : ℝ) (hg : 0 ≤ g) (M : ℕ) (hM : 1 ≤ M)
    (ih : ∀ z < M, Real.log (lcmUpto z : ℝ) ≤ g * z) :
    ∑ j, (s.m j : ℝ) * Real.log (lcmUpto (M / s.Y j) : ℝ) ≤ g * (s.Sq : ℝ) * M := by
  rw [s.Sq_cast, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hY2 := hY j
  have hlt : M / s.Y j < M := Nat.div_lt_self (by omega) (by omega)
  have h1 := ih _ hlt
  have hc : ((M / s.Y j : ℕ) : ℝ) ≤ (M : ℝ) / s.Y j := Nat.cast_div_le
  have hYR : (0 : ℝ) < s.Y j := by exact_mod_cast (show 0 < s.Y j by omega)
  have hm : (0 : ℝ) ≤ s.m j := by positivity
  have h2 : Real.log (lcmUpto (M / s.Y j) : ℝ) ≤ g * ((M : ℝ) / s.Y j) :=
    h1.trans (mul_le_mul_of_nonneg_left hc hg)
  calc (s.m j : ℝ) * Real.log (lcmUpto (M / s.Y j) : ℝ) ≤ s.m j * (g * ((M : ℝ) / s.Y j)) :=
        mul_le_mul_of_nonneg_left h2 hm
    _ = g * ((s.m j : ℝ) / s.Y j) * M := by field_simp

/-- **Lower use of a staircase:** `Σ e_j ψ(⌊M/Z_j⌋) ≥ gl·S·M − (gl + C)·tot`
from `ψ(z) ≥ gl z − C` below `M`. -/
theorem sum_lo (hY : ∀ j, 2 ≤ s.Y j) (gl C : ℝ) (hgl : 0 ≤ gl) (M : ℕ) (hM : 1 ≤ M)
    (ih : ∀ z < M, gl * z - C ≤ Real.log (lcmUpto z : ℝ)) :
    gl * (s.Sq : ℝ) * M - (gl + C) * (s.tot : ℝ)
      ≤ ∑ j, (s.m j : ℝ) * Real.log (lcmUpto (M / s.Y j) : ℝ) := by
  rw [s.Sq_cast, s.tot_cast, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hY2 := hY j
  have hlt : M / s.Y j < M := Nat.div_lt_self (by omega) (by omega)
  have h1 := ih _ hlt
  have hYR : (0 : ℝ) < s.Y j := by exact_mod_cast (show 0 < s.Y j by omega)
  have hfl : (M : ℝ) / s.Y j - 1 ≤ ((M / s.Y j : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((M : ℝ) / (s.Y j : ℝ))
    rw [Nat.floor_div_eq_div] at this
    linarith
  have hm : (0 : ℝ) ≤ s.m j := by positivity
  have h2 : gl * ((M : ℝ) / s.Y j - 1) - C ≤ Real.log (lcmUpto (M / s.Y j) : ℝ) :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_left hfl hgl]) h1
  have h3 := mul_le_mul_of_nonneg_left h2 hm
  have e : gl * ((s.m j : ℝ) / s.Y j) * M - (gl + C) * s.m j
      = s.m j * (gl * ((M : ℝ) / s.Y j - 1) - C) := by field_simp; ring
  rw [e]; exact h3

end Stair

namespace Cert

variable {k : ℕ} (c : Cert k)

/-! ### Basic certificates (no sign condition on `F`) -/

/-- Divisors of the period and `Σ aᵢ L/nᵢ = 0`. -/
def Basic : Prop :=
  (∀ i, 0 < c.n i ∧ c.n i ∣ c.L) ∧ 0 < c.L ∧ (∑ i, c.a i * ((c.L / c.n i : ℕ) : ℤ)) = 0

theorem b_n_le_L (h : c.Basic) (i : Fin k) : c.n i ≤ c.L :=
  Nat.le_of_dvd h.2.1 (h.1 i).2

theorem b_n_pos (h : c.Basic) (i : Fin k) : (0 : ℝ) < c.n i := by
  exact_mod_cast (h.1 i).1

theorem b_sum_a_div (h : c.Basic) (M : ℝ) : ∑ i, (c.a i : ℝ) * (M / c.n i) = 0 := by
  have hL : (0 : ℝ) < c.L := by exact_mod_cast h.2.1
  have hsum : ∑ i, (c.a i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) = 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h.2.2
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] using this
  have e : ∀ i, (c.a i : ℝ) * (M / c.n i) = M / c.L * ((c.a i : ℝ) * ((c.L / c.n i : ℕ) : ℝ)) := by
    intro i
    obtain ⟨hpos, hdvd⟩ := h.1 i
    have hn : (0 : ℝ) < c.n i := by exact_mod_cast hpos
    rw [Nat.cast_div hdvd hn.ne']
    field_simp
  simp_rw [e]
  rw [← Finset.mul_sum, hsum, mul_zero]

theorem b_Gp_pos (h : c.Basic) : 0 < c.Gp :=
  Finset.prod_pos fun i _ => pow_pos (h.1 i).1 _

theorem b_Gm_pos (h : c.Basic) : 0 < c.Gm :=
  Finset.prod_pos fun i _ => pow_pos (h.1 i).1 _

theorem b_log_Gp (h : c.Basic) : Real.log (c.Gp : ℝ)
    = ∑ i, (c.ap i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i : ℝ) := by
  unfold Gp
  push_cast
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (c.b_n_pos h i).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_pow]; push_cast; ring

theorem b_log_Gm (h : c.Basic) : Real.log (c.Gm : ℝ)
    = ∑ i, (c.am i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i : ℝ) := by
  unfold Gm
  push_cast
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (c.b_n_pos h i).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_pow]; push_cast; ring

theorem b_term_le (h : c.Basic) (M : ℕ) (hM : c.L ≤ M) (i : Fin k) :
    (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ) - (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ)
      ≤ (Real.log M - 1) * (((c.ap i : ℝ) - c.am i) * (M / c.n i))
        + M / c.L * ((c.am i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i)
          - (c.ap i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i))
        + ((c.ap i : ℝ) / 2 + c.am i) * Real.log M + c.ap i := by
  obtain ⟨hpos, hdvd⟩ := h.1 i
  have hnL := c.b_n_le_L h i
  have hL : 0 < c.L := h.2.1
  have hn : (0 : ℝ) < c.n i := by exact_mod_cast hpos
  have hLR : (0 : ℝ) < c.L := by exact_mod_cast hL
  have hMR : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le hL hM)
  set y : ℝ := (M : ℝ) / c.n i with hy
  set m := M / c.n i with hm
  have hm1 : 1 ≤ m := (Nat.one_le_div_iff hpos).mpr (hnL.trans hM)
  have hmy : (m : ℝ) ≤ y := Nat.cast_div_le
  have hym : y < m + 1 := by
    have := Nat.lt_floor_add_one y
    rwa [hy, Nat.floor_div_eq_div] at this
  have hU := log_factorial_le_real m y hm1 hmy
  have hLo := log_factorial_ge_real m y hm1 hmy hym
  have hly : Real.log y = Real.log M - Real.log (c.n i) := Real.log_div hMR.ne' hn.ne'
  have hln : 0 ≤ Real.log (c.n i : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
  have hlyM : Real.log y ≤ Real.log M := by rw [hly]; linarith
  have hLn : ((c.L / c.n i : ℕ) : ℝ) = (c.L : ℝ) / c.n i := Nat.cast_div hdvd hn.ne'
  have hyl : y * Real.log (c.n i : ℝ)
      = M / c.L * (((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i)) := by
    rw [hLn, hy]; field_simp
  have hS : y * Real.log y - y = y * (Real.log M - 1) - y * Real.log (c.n i) := by
    rw [hly]; ring
  rw [hS, hyl] at hU hLo
  have hA : (0 : ℝ) ≤ c.ap i := by positivity
  have hB : (0 : ℝ) ≤ c.am i := by positivity
  have e1 := mul_le_mul_of_nonneg_left hU hA
  have e2 := mul_le_mul_of_nonneg_left hLo hB
  have e3 := mul_le_mul_of_nonneg_left hlyM hA
  have e4 := mul_le_mul_of_nonneg_left hlyM hB
  linarith

theorem b_term_ge (h : c.Basic) (M : ℕ) (hM : c.L ≤ M) (i : Fin k) :
    (Real.log M - 1) * (((c.ap i : ℝ) - c.am i) * (M / c.n i))
        + M / c.L * ((c.am i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i)
          - (c.ap i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i))
        - ((c.ap i : ℝ) + c.am i / 2) * Real.log M - c.am i
      ≤ (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        - (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ) := by
  obtain ⟨hpos, hdvd⟩ := h.1 i
  have hnL := c.b_n_le_L h i
  have hL : 0 < c.L := h.2.1
  have hn : (0 : ℝ) < c.n i := by exact_mod_cast hpos
  have hMR : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le hL hM)
  set y : ℝ := (M : ℝ) / c.n i with hy
  set m := M / c.n i with hm
  have hm1 : 1 ≤ m := (Nat.one_le_div_iff hpos).mpr (hnL.trans hM)
  have hmy : (m : ℝ) ≤ y := Nat.cast_div_le
  have hym : y < m + 1 := by
    have := Nat.lt_floor_add_one y
    rwa [hy, Nat.floor_div_eq_div] at this
  have hU := log_factorial_le_real m y hm1 hmy
  have hLo := log_factorial_ge_real m y hm1 hmy hym
  have hly : Real.log y = Real.log M - Real.log (c.n i) := Real.log_div hMR.ne' hn.ne'
  have hln : 0 ≤ Real.log (c.n i : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
  have hlyM : Real.log y ≤ Real.log M := by rw [hly]; linarith
  have hLn : ((c.L / c.n i : ℕ) : ℝ) = (c.L : ℝ) / c.n i := Nat.cast_div hdvd hn.ne'
  have hLR : (0 : ℝ) < c.L := by exact_mod_cast hL
  have hyl : y * Real.log (c.n i : ℝ)
      = M / c.L * (((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i)) := by
    rw [hLn, hy]; field_simp
  have hS : y * Real.log y - y = y * (Real.log M - 1) - y * Real.log (c.n i) := by
    rw [hly]; ring
  rw [hS, hyl] at hU hLo
  have hA : (0 : ℝ) ≤ c.ap i := by positivity
  have hB : (0 : ℝ) ≤ c.am i := by positivity
  have e1 := mul_le_mul_of_nonneg_left hLo hA
  have e2 := mul_le_mul_of_nonneg_left hU hB
  have e3 := mul_le_mul_of_nonneg_left hlyM hA
  have e4 := mul_le_mul_of_nonneg_left hlyM hB
  linarith

/-- The factorial ratio from above, for `M ≥ L`. -/
theorem b_log_ratio_le (h : c.Basic) (M : ℕ) (hM : c.L ≤ M) :
    ∑ i, (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        - ∑ i, (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ)
      ≤ M / c.L * (Real.log c.Gm - Real.log c.Gp)
        + (∑ i, ((c.ap i : ℝ) / 2 + c.am i)) * Real.log M + ∑ i, (c.ap i : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ => c.b_term_le h M hM i).trans (le_of_eq ?_)
  have hz := c.b_sum_a_div h M
  simp_rw [← c.ap_sub_am_real] at hz
  rw [c.b_log_Gm h, c.b_log_Gp h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hz, mul_zero, zero_add]

/-- The factorial ratio from below, for `M ≥ L`. -/
theorem b_log_ratio_ge (h : c.Basic) (M : ℕ) (hM : c.L ≤ M) :
    M / c.L * (Real.log c.Gm - Real.log c.Gp)
        - (∑ i, ((c.ap i : ℝ) + c.am i / 2)) * Real.log M - ∑ i, (c.am i : ℝ)
      ≤ ∑ i, (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        - ∑ i, (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => c.b_term_ge h M hM i)
  have hz := c.b_sum_a_div h M
  simp_rw [← c.ap_sub_am_real] at hz
  rw [c.b_log_Gm h, c.b_log_Gp h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hz, mul_zero, zero_add]

/-- `log G⁻ − log G⁺ ≤ P/Q` from one integer comparison. -/
theorem b_log_G_le (h : c.Basic) (P Q : ℕ) (hQ : 0 < Q)
    (hG : c.Gm ^ Q * 10 ^ (10 * P) ≤ c.Gp ^ Q * 27182818283 ^ P) :
    Real.log c.Gm - Real.log c.Gp ≤ (P : ℝ) / Q := by
  have hGp : (0 : ℝ) < c.Gp := by exact_mod_cast c.b_Gp_pos h
  have hGm : (0 : ℝ) < c.Gm := by exact_mod_cast c.b_Gm_pos h
  have hR : ((c.Gm ^ Q * 10 ^ (10 * P) : ℕ) : ℝ) ≤ ((c.Gp ^ Q * 27182818283 ^ P : ℕ) : ℝ) := by
    exact_mod_cast hG
  push_cast at hR
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  have he : Real.log (27182818283 : ℝ) - 10 * Real.log 10 ≤ 1 := by
    have h1 : Real.log (27182818283 : ℝ) = Real.log (2.7182818283 : ℝ) + 10 * Real.log 10 := by
      rw [show (27182818283 : ℝ) = 2.7182818283 * 10 ^ 10 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; ring
    have h2 : Real.log (2.7182818283 : ℝ) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      linarith
    linarith
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [le_div_iff₀ hQR]
  push_cast at hl
  have hP : (0 : ℝ) ≤ P := by positivity
  nlinarith [mul_le_mul_of_nonneg_left he hP]

/-- `P/Q ≤ log G⁻ − log G⁺` from one integer comparison. -/
theorem b_log_G_ge (h : c.Basic) (P Q : ℕ) (hQ : 0 < Q)
    (hG : c.Gp ^ Q * 27182818286 ^ P ≤ c.Gm ^ Q * 10 ^ (10 * P)) :
    (P : ℝ) / Q ≤ Real.log c.Gm - Real.log c.Gp := by
  have hGp : (0 : ℝ) < c.Gp := by exact_mod_cast c.b_Gp_pos h
  have hGm : (0 : ℝ) < c.Gm := by exact_mod_cast c.b_Gm_pos h
  have hR : ((c.Gp ^ Q * 27182818286 ^ P : ℕ) : ℝ) ≤ ((c.Gm ^ Q * 10 ^ (10 * P) : ℕ) : ℝ) := by
    exact_mod_cast hG
  push_cast at hR
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  have he : 1 ≤ Real.log (27182818286 : ℝ) - 10 * Real.log 10 := by
    have h1 : Real.log (27182818286 : ℝ) = Real.log (2.7182818286 : ℝ) + 10 * Real.log 10 := by
      rw [show (27182818286 : ℝ) = 2.7182818286 * 10 ^ 10 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; ring
    have h2 : 1 ≤ Real.log (2.7182818286 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [div_le_iff₀ hQR]
  push_cast at hl
  have hP : (0 : ℝ) ≤ P := by positivity
  nlinarith [mul_le_mul_of_nonneg_left he hP]

/-! ### Legendre bookkeeping -/

theorem fact_lcm_pow {p : ℕ} (hp : p.Prime) (M D b : ℕ) (hb : Nat.log p M < b) :
    (lcmUpto M ^ D).factorization p = ∑ i ∈ Ico 1 b, D * (if 1 ≤ M / p ^ i then 1 else 0) := by
  have hp1 := hp.one_lt
  rw [Nat.factorization_pow]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, factorization_lcmUpto _ hp]
  rw [← ChebyshevElem.sum_ite_pow_le p M b hp1 hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : 0 < p ^ i := pow_pos (by omega) i
  simp only [Nat.one_le_div_iff hpi]

theorem fact_prod_fact {p : ℕ} (hp : p.Prime) (M b : ℕ) (hb : Nat.log p M < b) (w : Fin k → ℕ) :
    (∏ i, (M / c.n i)! ^ w i).factorization p
      = ∑ j ∈ Ico 1 b, ∑ i, w i * (M / p ^ j / c.n i) := by
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (factorial_ne_zero _))]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.factorization_factorial hp (lt_of_le_of_lt
    (Nat.log_mono_right (Nat.div_le_self M (c.n i))) hb), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (c.n i)]

/-! ### Upper staircase certificates -/

/-- Upper check: `D + E(y) ≤ F(y) + U(y)` for `1 ≤ y < T + L`, all steps in `[2, T]`. -/
def UpOk {J₁ J₂ : ℕ} (U : Stair J₁) (E : Stair J₂) (T : ℕ) : Prop :=
  c.Basic ∧ (∀ j, 2 ≤ U.Y j ∧ U.Y j ≤ T) ∧ (∀ j, 2 ≤ E.Y j ∧ E.Y j ≤ T) ∧ 1 ≤ T ∧
    ∀ y < T + c.L, 1 ≤ y → (c.D : ℤ) + E.U y ≤ c.F y + U.U y

instance {J₁ J₂ : ℕ} (U : Stair J₁) (E : Stair J₂) (T : ℕ) : Decidable (c.UpOk U E T) := by
  unfold UpOk Basic; infer_instance

/-- Lower check: `F(y) + E(y) ≤ D + U(y)` for `1 ≤ y < T + L`, all steps in `[2, T]`. -/
def LoOk {J₁ J₂ : ℕ} (U : Stair J₁) (E : Stair J₂) (T : ℕ) : Prop :=
  c.Basic ∧ (∀ j, 2 ≤ U.Y j ∧ U.Y j ≤ T) ∧ (∀ j, 2 ≤ E.Y j ∧ E.Y j ≤ T) ∧ 1 ≤ T ∧
    ∀ y < T + c.L, 1 ≤ y → c.F y + E.U y ≤ (c.D : ℤ) + U.U y

instance {J₁ J₂ : ℕ} (U : Stair J₁) (E : Stair J₂) (T : ℕ) : Decidable (c.LoOk U E T) := by
  unfold LoOk Basic; infer_instance

theorem up_floor {J₁ J₂ : ℕ} {U : Stair J₁} {E : Stair J₂} {T : ℕ} (h : c.UpOk U E T) :
    ∀ y, 1 ≤ y → (c.D : ℤ) + E.U y ≤ c.F y + U.U y := by
  obtain ⟨hb, hU, hE, hT, hchk⟩ := h
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro hy
  rcases Nat.lt_or_ge y (T + c.L) with hlt | hge
  · exact hchk y hlt hy
  · have h1 := ih (y - c.L) (by have := hb.2.1; omega) (by omega)
    have hF : c.F y = c.F (y - c.L) := by
      have := c.F_add' hb.1 hb.2.2 1 (y - c.L)
      rw [show c.L * 1 + (y - c.L) = y by omega] at this
      exact this
    have hUy : U.U y = U.U (y - c.L) := by
      rw [U.U_const (fun j => (hU j).2) (by omega), U.U_const (fun j => (hU j).2) (by omega)]
    have hEy : E.U y = E.U (y - c.L) := by
      rw [E.U_const (fun j => (hE j).2) (by omega), E.U_const (fun j => (hE j).2) (by omega)]
    rw [hF, hUy, hEy]; exact h1

theorem lo_floor {J₁ J₂ : ℕ} {U : Stair J₁} {E : Stair J₂} {T : ℕ} (h : c.LoOk U E T) :
    ∀ y, 1 ≤ y → c.F y + E.U y ≤ (c.D : ℤ) + U.U y := by
  obtain ⟨hb, hU, hE, hT, hchk⟩ := h
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro hy
  rcases Nat.lt_or_ge y (T + c.L) with hlt | hge
  · exact hchk y hlt hy
  · have h1 := ih (y - c.L) (by have := hb.2.1; omega) (by omega)
    have hF : c.F y = c.F (y - c.L) := by
      have := c.F_add' hb.1 hb.2.2 1 (y - c.L)
      rw [show c.L * 1 + (y - c.L) = y by omega] at this
      exact this
    have hUy : U.U y = U.U (y - c.L) := by
      rw [U.U_const (fun j => (hU j).2) (by omega), U.U_const (fun j => (hU j).2) (by omega)]
    have hEy : E.U y = E.U (y - c.L) := by
      rw [E.U_const (fun j => (hE j).2) (by omega), E.U_const (fun j => (hE j).2) (by omega)]
    rw [hF, hUy, hEy]; exact h1

theorem up_floor_nat {J₁ J₂ : ℕ} {U : Stair J₁} {E : Stair J₂} {T : ℕ} (h : c.UpOk U E T)
    (y : ℕ) :
    c.D * (if 1 ≤ y then 1 else 0) + ∑ i, c.am i * (y / c.n i) + E.U y
      ≤ ∑ i, c.ap i * (y / c.n i) + U.U y := by
  have hs := c.F_split y
  by_cases h1 : 1 ≤ y
  · have hF := c.up_floor h y h1
    rw [if_pos h1]; omega
  · have hy : y = 0 := by omega
    subst hy
    rw [E.U_zero (fun j => by have := (h.2.2.1 j).1; omega)]
    simp

theorem lo_floor_nat {J₁ J₂ : ℕ} {U : Stair J₁} {E : Stair J₂} {T : ℕ} (h : c.LoOk U E T)
    (y : ℕ) :
    ∑ i, c.ap i * (y / c.n i) + E.U y
      ≤ c.D * (if 1 ≤ y then 1 else 0) + ∑ i, c.am i * (y / c.n i) + U.U y := by
  have hs := c.F_split y
  by_cases h1 : 1 ≤ y
  · have hF := c.lo_floor h y h1
    rw [if_pos h1]; omega
  · have hy : y = 0 := by omega
    subst hy
    rw [E.U_zero (fun j => by have := (h.2.2.1 j).1; omega)]
    simp

/-- **Upper staircase divisibility.** -/
theorem up_dvd {J₁ J₂ : ℕ} {U : Stair J₁} {E : Stair J₂} {T : ℕ} (h : c.UpOk U E T) (M : ℕ) :
    lcmUpto M ^ c.D * (∏ i, (M / c.n i)! ^ c.am i) * E.P M
      ∣ (∏ i, (M / c.n i)! ^ c.ap i) * U.P M := by
  have hPm : ∏ i, (M / c.n i)! ^ c.am i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hPp : ∏ i, (M / c.n i)! ^ c.ap i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hL1 : lcmUpto M ^ c.D ≠ 0 := pow_ne_zero _ (lcmUpto_ne_zero _)
  have hE0 := (E.P_pos M).ne'
  have hU0 := (U.P_pos M).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (mul_ne_zero (mul_ne_zero hL1 hPm) hE0)
    (mul_ne_zero hPp hU0)]
  intro p hp
  set b := Nat.log p M + 1 with hb
  have hbl : Nat.log p M < b := by omega
  rw [Nat.factorization_mul (mul_ne_zero hL1 hPm) hE0, Nat.factorization_mul hL1 hPm,
    Nat.factorization_mul hPp hU0]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [fact_lcm_pow hp M c.D b hbl, c.fact_prod_fact hp M b hbl,
    c.fact_prod_fact hp M b hbl,
    E.factorization_P (fun j => by have := (h.2.2.1 j).1; omega) hp M b hbl,
    U.factorization_P (fun j => by have := (h.2.1 j).1; omega) hp M b hbl,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => c.up_floor_nat h (M / p ^ j)

/-- **Lower staircase divisibility.** -/
theorem lo_dvd {J₁ J₂ : ℕ} {U : Stair J₁} {E : Stair J₂} {T : ℕ} (h : c.LoOk U E T) (M : ℕ) :
    (∏ i, (M / c.n i)! ^ c.ap i) * E.P M
      ∣ lcmUpto M ^ c.D * (∏ i, (M / c.n i)! ^ c.am i) * U.P M := by
  have hPm : ∏ i, (M / c.n i)! ^ c.am i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hPp : ∏ i, (M / c.n i)! ^ c.ap i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hL1 : lcmUpto M ^ c.D ≠ 0 := pow_ne_zero _ (lcmUpto_ne_zero _)
  have hE0 := (E.P_pos M).ne'
  have hU0 := (U.P_pos M).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (mul_ne_zero hPp hE0)
    (mul_ne_zero (mul_ne_zero hL1 hPm) hU0)]
  intro p hp
  set b := Nat.log p M + 1 with hb
  have hbl : Nat.log p M < b := by omega
  rw [Nat.factorization_mul (mul_ne_zero hL1 hPm) hU0, Nat.factorization_mul hL1 hPm,
    Nat.factorization_mul hPp hE0]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [fact_lcm_pow hp M c.D b hbl, c.fact_prod_fact hp M b hbl,
    c.fact_prod_fact hp M b hbl,
    E.factorization_P (fun j => by have := (h.2.2.1 j).1; omega) hp M b hbl,
    U.factorization_P (fun j => by have := (h.2.1 j).1; omega) hp M b hbl,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => c.lo_floor_nat h (M / p ^ j)

/-! ### Logarithms -/

theorem log_prod_fact (M : ℕ) (w : Fin k → ℕ) :
    Real.log ((∏ i, (M / c.n i)! ^ w i : ℕ) : ℝ)
      = ∑ i, (w i : ℝ) * Real.log ((M / c.n i)! : ℝ) := by
  have f : ∀ m : ℕ, (0 : ℝ) < (m ! : ℝ) := fun m => by exact_mod_cast factorial_pos m
  push_cast
  rw [Real.log_prod (fun i _ => (pow_pos (f _) _).ne')]
  simp only [Real.log_pow]

theorem up_log_step {J₁ J₂ : ℕ} {U : Stair J₁} {E : Stair J₂} {T : ℕ} (h : c.UpOk U E T)
    (M : ℕ) :
    (c.D : ℝ) * Real.log (lcmUpto M : ℝ) + ∑ i, (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        + ∑ j, (E.m j : ℝ) * Real.log (lcmUpto (M / E.Y j) : ℝ)
      ≤ ∑ i, (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        + ∑ j, (U.m j : ℝ) * Real.log (lcmUpto (M / U.Y j) : ℝ) := by
  have hPm : 0 < ∏ i, (M / c.n i)! ^ c.am i :=
    Finset.prod_pos fun i _ => pow_pos (factorial_pos _) _
  have hPp : 0 < ∏ i, (M / c.n i)! ^ c.ap i :=
    Finset.prod_pos fun i _ => pow_pos (factorial_pos _) _
  have hL := lcmUpto_pos M
  have hE := E.P_pos M
  have hU := U.P_pos M
  have hd := Nat.le_of_dvd (by positivity) (c.up_dvd h M)
  have hdR : ((lcmUpto M ^ c.D * (∏ i, (M / c.n i)! ^ c.am i) * E.P M : ℕ) : ℝ)
      ≤ (((∏ i, (M / c.n i)! ^ c.ap i) * U.P M : ℕ) : ℝ) := by exact_mod_cast hd
  have hlog := Real.log_le_log (by positivity) hdR
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), c.log_prod_fact, c.log_prod_fact,
    E.log_P, U.log_P, Nat.cast_pow, Real.log_pow] at hlog
  exact hlog

theorem lo_log_step {J₁ J₂ : ℕ} {U : Stair J₁} {E : Stair J₂} {T : ℕ} (h : c.LoOk U E T)
    (M : ℕ) :
    ∑ i, (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        + ∑ j, (E.m j : ℝ) * Real.log (lcmUpto (M / E.Y j) : ℝ)
      ≤ (c.D : ℝ) * Real.log (lcmUpto M : ℝ) + ∑ i, (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        + ∑ j, (U.m j : ℝ) * Real.log (lcmUpto (M / U.Y j) : ℝ) := by
  have hPm : 0 < ∏ i, (M / c.n i)! ^ c.am i :=
    Finset.prod_pos fun i _ => pow_pos (factorial_pos _) _
  have hPp : 0 < ∏ i, (M / c.n i)! ^ c.ap i :=
    Finset.prod_pos fun i _ => pow_pos (factorial_pos _) _
  have hL := lcmUpto_pos M
  have hE := E.P_pos M
  have hU := U.P_pos M
  have hd := Nat.le_of_dvd (by positivity) (c.lo_dvd h M)
  have hdR : (((∏ i, (M / c.n i)! ^ c.ap i) * E.P M : ℕ) : ℝ)
      ≤ ((lcmUpto M ^ c.D * (∏ i, (M / c.n i)! ^ c.am i) * U.P M : ℕ) : ℝ) := by
    exact_mod_cast hd
  have hlog := Real.log_le_log (by positivity) hdR
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), c.log_prod_fact, c.log_prod_fact,
    E.log_P, U.log_P, Nat.cast_pow, Real.log_pow] at hlog
  exact hlog

end Cert

/-! ### The margin lemma and the joint induction -/

/-- `β log M + γ ≤ κ M` for `M ≥ M₀`, from the same at `M₀` and `β/M₀ ≤ κ`. -/
theorem margin_of {β γ κ : ℝ} {M₀ M : ℕ} (hβ : 0 ≤ β) (hM₀ : 0 < M₀) (hMM : M₀ ≤ M)
    (hκ : β / M₀ ≤ κ) (hmarg : β * Real.log M₀ + γ ≤ κ * M₀) :
    β * Real.log M + γ ≤ κ * M := by
  have hM0R : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
  have hMMR : (M₀ : ℝ) ≤ M := by exact_mod_cast hMM
  have hMR : (0 : ℝ) < M := lt_of_lt_of_le hM0R hMMR
  have hlogM : Real.log M ≤ Real.log M₀ + M / M₀ - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hMR hM0R)
    rw [Real.log_div hMR.ne' hM0R.ne'] at this
    linarith
  have hκ0 : 0 ≤ κ - β / M₀ := by linarith
  have hlin : (κ - β / M₀) * M₀ ≤ (κ - β / M₀) * M := mul_le_mul_of_nonneg_left hMMR hκ0
  have hβM : β / M₀ * M₀ = β := by field_simp
  have hβM' : β * (M / M₀) = β / M₀ * M := by ring
  have hlogβ := mul_le_mul_of_nonneg_left hlogM hβ
  nlinarith

/-- **Joint staircase induction.**  An upper certificate `(cu, U, E)` and a lower certificate
`(cl, U', E')`, both with the factorial ratio bounded by one integer comparison, a base range
`M ≤ M₀` where both bounds hold, and the two margins give, for every `M`,
`gl·M − C ≤ log lcm(1..M) ≤ g·M`.

Upper margin: `κu = Du g − Pu/(Qu Lu) − g·S_U + gl·S_E`,
`βu log M₀ + γu + (gl + C)·tot_E ≤ κu M₀`.
Lower margin: `κl = Pl/(Ql Ll) + gl·S_E' − g·S_U' − Dl gl`,
`βl log M₀ + γl + (gl + C)·tot_E' ≤ κl M₀ + Dl C`. -/
theorem log_lcm_stair {k₁ k₂ J₁ J₂ J₃ J₄ : ℕ}
    (cu : Cert k₁) (U : Stair J₁) (E : Stair J₂) (Tu : ℕ) (hu : cu.UpOk U E Tu)
    (cl : Cert k₂) (U' : Stair J₃) (E' : Stair J₄) (Tl : ℕ) (hl : cl.LoOk U' E' Tl)
    (Pu Qu : ℕ) (hQu : 0 < Qu)
    (hGu : cu.Gm ^ Qu * 10 ^ (10 * Pu) ≤ cu.Gp ^ Qu * 27182818283 ^ Pu)
    (Pl Ql : ℕ) (hQl : 0 < Ql)
    (hGl : cl.Gp ^ Ql * 27182818286 ^ Pl ≤ cl.Gm ^ Ql * 10 ^ (10 * Pl))
    (g gl C : ℝ) (hg : 0 ≤ g) (hgl : 0 ≤ gl) (hC : 0 ≤ C) (hDu : 0 < cu.D) (hDl : 0 < cl.D)
    (M₀ : ℕ) (hM₀u : cu.L ≤ M₀) (hM₀l : cl.L ≤ M₀)
    (hbase : ∀ M ≤ M₀, Real.log (lcmUpto M : ℝ) ≤ g * M ∧ gl * M - C ≤ Real.log (lcmUpto M : ℝ))
    (hκu : (∑ i, ((cu.ap i : ℝ) / 2 + cu.am i)) / M₀
      ≤ cu.D * g - (Pu : ℝ) / Qu / cu.L - g * (U.Sq : ℝ) + gl * (E.Sq : ℝ))
    (hmu : (∑ i, ((cu.ap i : ℝ) / 2 + cu.am i)) * Real.log M₀ + ∑ i, (cu.ap i : ℝ)
        + (gl + C) * (E.tot : ℝ)
      ≤ (cu.D * g - (Pu : ℝ) / Qu / cu.L - g * (U.Sq : ℝ) + gl * (E.Sq : ℝ)) * M₀)
    (hκl : (∑ i, ((cl.ap i : ℝ) + cl.am i / 2)) / M₀
      ≤ (Pl : ℝ) / Ql / cl.L + gl * (E'.Sq : ℝ) - g * (U'.Sq : ℝ) - cl.D * gl)
    (hml : (∑ i, ((cl.ap i : ℝ) + cl.am i / 2)) * Real.log M₀ + ∑ i, (cl.am i : ℝ)
        + (gl + C) * (E'.tot : ℝ) - cl.D * C
      ≤ ((Pl : ℝ) / Ql / cl.L + gl * (E'.Sq : ℝ) - g * (U'.Sq : ℝ) - cl.D * gl) * M₀) :
    ∀ M, Real.log (lcmUpto M : ℝ) ≤ g * M ∧ gl * M - C ≤ Real.log (lcmUpto M : ℝ) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  rcases le_or_gt M M₀ with hsmall | hbig
  · exact hbase M hsmall
  have hLu : 0 < cu.L := hu.1.2.1
  have hM₀pos : 0 < M₀ := lt_of_lt_of_le hLu hM₀u
  have hM1 : 1 ≤ M := by omega
  have ihu : ∀ z < M, Real.log (lcmUpto z : ℝ) ≤ g * z := fun z hz => (ih z hz).1
  have ihl : ∀ z < M, gl * z - C ≤ Real.log (lcmUpto z : ℝ) := fun z hz => (ih z hz).2
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  constructor
  · -- upper
    have hstep := cu.up_log_step hu M
    have hrat := cu.b_log_ratio_le hu.1 M (hM₀u.trans hbig.le)
    have hG := cu.b_log_G_le hu.1 Pu Qu hQu hGu
    have hUs := U.sum_up (fun j => (hu.2.1 j).1) g hg M hM1 ihu
    have hEs := E.sum_lo (fun j => (hu.2.2.1 j).1) gl C hgl M hM1 ihl
    have hLR : (0 : ℝ) < cu.L := by exact_mod_cast hLu
    have hML : (0 : ℝ) ≤ M / cu.L := by positivity
    have h4 : M / cu.L * (Real.log cu.Gm - Real.log cu.Gp) ≤ (Pu : ℝ) / Qu / cu.L * M := by
      calc M / cu.L * (Real.log cu.Gm - Real.log cu.Gp) ≤ M / cu.L * ((Pu : ℝ) / Qu) :=
            mul_le_mul_of_nonneg_left hG hML
        _ = (Pu : ℝ) / Qu / cu.L * M := by ring
    have hβ0 : 0 ≤ ∑ i, ((cu.ap i : ℝ) / 2 + cu.am i) :=
      Finset.sum_nonneg fun i _ => by positivity
    have hm := margin_of (γ := ∑ i, (cu.ap i : ℝ) + (gl + C) * (E.tot : ℝ)) hβ0 hM₀pos
      hbig.le hκu (by linarith)
    have hDR : (0 : ℝ) < cu.D := by exact_mod_cast hDu
    have key : (cu.D : ℝ) * Real.log (lcmUpto M : ℝ) ≤ cu.D * (g * M) := by
      nlinarith
    exact le_of_mul_le_mul_left key hDR
  · -- lower
    have hLl : 0 < cl.L := hl.1.2.1
    have hstep := cl.lo_log_step hl M
    have hrat := cl.b_log_ratio_ge hl.1 M (hM₀l.trans hbig.le)
    have hG := cl.b_log_G_ge hl.1 Pl Ql hQl hGl
    have hUs := U'.sum_up (fun j => (hl.2.1 j).1) g hg M hM1 ihu
    have hEs := E'.sum_lo (fun j => (hl.2.2.1 j).1) gl C hgl M hM1 ihl
    have hLR : (0 : ℝ) < cl.L := by exact_mod_cast hLl
    have hML : (0 : ℝ) ≤ M / cl.L := by positivity
    have h4 : (Pl : ℝ) / Ql / cl.L * M ≤ M / cl.L * (Real.log cl.Gm - Real.log cl.Gp) := by
      calc (Pl : ℝ) / Ql / cl.L * M = M / cl.L * ((Pl : ℝ) / Ql) := by ring
        _ ≤ M / cl.L * (Real.log cl.Gm - Real.log cl.Gp) := mul_le_mul_of_nonneg_left hG hML
    have hβ0 : 0 ≤ ∑ i, ((cl.ap i : ℝ) + cl.am i / 2) :=
      Finset.sum_nonneg fun i _ => by positivity
    have hm := margin_of (γ := ∑ i, (cl.am i : ℝ) + (gl + C) * (E'.tot : ℝ) - cl.D * C) hβ0
      hM₀pos hbig.le hκl (by linarith)
    have hDR : (0 : ℝ) < cl.D := by exact_mod_cast hDl
    have key : (cl.D : ℝ) * (gl * M - C) ≤ cl.D * Real.log (lcmUpto M : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_left key hDR

/-! ### Base range, both directions -/

/-- Running check of both base bounds: `log₂ lcm(1..j) < ⌊j·u/v⌋` and
`⌊j·u'/v'⌋ ≤ log₂ lcm(1..j) + w` for `j = m, …, m + f − 1`. -/
def baseGo2 (u v u' v' w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, acc, m =>
    let acc' := Nat.lcm acc m
    let l := acc'.log2
    if l < m * u / v ∧ m * u' / v' ≤ l + w then baseGo2 u v u' v' w f acc' (m + 1) else false

theorem baseGo2_spec (u v u' v' w : ℕ) : ∀ f m,
    baseGo2 u v u' v' w f (lcmUpto m) (m + 1) = true →
    ∀ j, m < j → j ≤ m + f →
      lcmUpto j < 2 ^ (j * u / v) ∧ 2 ^ (j * u' / v') ≤ 2 ^ w * lcmUpto j := by
  intro f
  induction f with
  | zero => intro m _ j h1 h2; omega
  | succ f ih =>
    intro m hgo j h1 h2
    simp only [baseGo2] at hgo
    rw [← Cert.lcmUpto_succ] at hgo
    by_cases hc : (lcmUpto (m + 1)).log2 < (m + 1) * u / v ∧
        (m + 1) * u' / v' ≤ (lcmUpto (m + 1)).log2 + w
    · rw [if_pos hc] at hgo
      rcases Nat.lt_or_ge (m + 1) j with hj | hj
      · exact ih (m + 1) hgo j hj (by omega)
      · rw [show j = m + 1 by omega]
        refine ⟨lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) hc.1), ?_⟩
        have h0 : lcmUpto (m + 1) ≠ 0 := lcmUpto_ne_zero _
        have hl : 2 ^ (lcmUpto (m + 1)).log2 ≤ lcmUpto (m + 1) := Nat.log2_self_le h0
        calc 2 ^ ((m + 1) * u' / v') ≤ 2 ^ ((lcmUpto (m + 1)).log2 + w) :=
              Nat.pow_le_pow_right (by norm_num) hc.2
          _ = 2 ^ w * 2 ^ (lcmUpto (m + 1)).log2 := by rw [pow_add, mul_comm]
          _ ≤ 2 ^ w * lcmUpto (m + 1) := Nat.mul_le_mul_left _ hl
    · rw [if_neg hc] at hgo; exact absurd hgo (by simp)

/-- Both base bounds from a successful run: `log lcm(1..M) ≤ g M` and `gl M − C ≤ log lcm(1..M)`
for `M ≤ M₀`, when `(u/v) log 2 ≤ g`, `gl ≤ (u'/v') log 2` and `(w + 1) log 2 + gl ≤ C`. -/
theorem base2_of_go (u v u' v' w M₀ : ℕ) (hv' : 0 < v')
    (hgo : baseGo2 u v u' v' w M₀ 1 1 = true) (g gl C : ℝ) (hgl : 0 ≤ gl)
    (hg : (u : ℝ) / v * Real.log 2 ≤ g) (hgl' : gl ≤ (u' : ℝ) / v' * Real.log 2)
    (hC : ((w : ℝ) + 1) * Real.log 2 ≤ C) :
    ∀ M ≤ M₀, Real.log (lcmUpto M : ℝ) ≤ g * M ∧ gl * M - C ≤ Real.log (lcmUpto M : ℝ) := by
  intro M hM
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp only [lcmUpto, Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by norm_num),
      Finset.lcm_empty, Nat.cast_one, Real.log_one, Nat.cast_zero, mul_zero, zero_sub]
    constructor
    · norm_num
    · have : 0 ≤ C := le_trans (by positivity) hC
      linarith
  have h0 : lcmUpto 0 = 1 := by simp [lcmUpto]
  have hspec := baseGo2_spec u v u' v' w M₀ 0 (by rw [h0]; exact hgo) M hMpos (by omega)
  have hpos : (0 : ℝ) < (lcmUpto M : ℝ) := by exact_mod_cast lcmUpto_pos _
  have hMR : (0 : ℝ) ≤ M := by positivity
  constructor
  · have hR : (lcmUpto M : ℝ) ≤ (2 : ℝ) ^ (M * u / v) := by exact_mod_cast hspec.1.le
    have hl := Real.log_le_log hpos hR
    rw [Real.log_pow] at hl
    have hfl : ((M * u / v : ℕ) : ℝ) ≤ (M : ℝ) * u / v := by
      have := Nat.cast_div_le (α := ℝ) (m := M * u) (n := v)
      push_cast at this; exact this
    calc Real.log (lcmUpto M : ℝ) ≤ ((M * u / v : ℕ) : ℝ) * Real.log 2 := hl
      _ ≤ (M : ℝ) * u / v * Real.log 2 := mul_le_mul_of_nonneg_right hfl hl2.le
      _ = M * ((u : ℝ) / v * Real.log 2) := by ring
      _ ≤ M * g := mul_le_mul_of_nonneg_left hg hMR
      _ = g * M := by ring
  · have hR : ((2 : ℝ) ^ (M * u' / v')) ≤ (2 : ℝ) ^ w * (lcmUpto M : ℝ) := by
      exact_mod_cast hspec.2
    have hl := Real.log_le_log (by positivity) hR
    rw [Real.log_mul (by positivity) hpos.ne', Real.log_pow, Real.log_pow] at hl
    have hfl : (M : ℝ) * u' / v' - 1 ≤ ((M * u' / v' : ℕ) : ℝ) := by
      have hv'R : (0 : ℝ) < v' := by exact_mod_cast hv'
      have := Nat.lt_floor_add_one ((M : ℝ) * u' / v')
      rw [show ((M : ℝ) * u' / v') = (((M * u' : ℕ) : ℝ) / (v' : ℝ)) by push_cast; ring,
        Nat.floor_div_eq_div] at this
      push_cast at this ⊢
      linarith
    have h1 : gl * M ≤ (M : ℝ) * u' / v' * Real.log 2 := by
      calc gl * M ≤ (u' : ℝ) / v' * Real.log 2 * M := mul_le_mul_of_nonneg_right hgl' hMR
        _ = (M : ℝ) * u' / v' * Real.log 2 := by ring
    have h2 := mul_le_mul_of_nonneg_right hfl hl2.le
    nlinarith

/-! ### A finer base check (eighth powers below `1000`) -/

/-- Upper base test at `m`: `acc⁸ < 2^⌊8mu/v⌋` for `m < 1000` (exact enough at small `m`),
else `log₂ acc < ⌊mu/v⌋`. -/
def upTest (u v m acc : ℕ) : Bool :=
  if m < 1000 then decide (acc ^ 8 < 2 ^ (m * u * 8 / v)) else decide (acc.log2 < m * u / v)

theorem upTest_spec (u v m acc : ℕ) (hacc : acc ≠ 0) (h : upTest u v m acc = true) :
    acc ^ 8 < 2 ^ (m * u * 8 / v) := by
  unfold upTest at h
  split_ifs at h with hm
  · exact of_decide_eq_true h
  · have hl := of_decide_eq_true h
    have h1 : acc < 2 ^ (m * u / v) :=
      lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) hl)
    have h2 : acc ^ 8 < (2 ^ (m * u / v)) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
    rw [← pow_mul] at h2
    refine lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) ?_)
    rcases Nat.eq_zero_or_pos v with hv | hv
    · subst hv; simp
    rw [Nat.le_div_iff_mul_le hv]
    calc m * u / v * 8 * v = m * u / v * v * 8 := by ring
      _ ≤ m * u * 8 := Nat.mul_le_mul_right 8 (Nat.div_mul_le_self _ _)

/-- Running check with the finer upper test. -/
def baseGo3 (u v u' v' w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, acc, m =>
    let acc' := Nat.lcm acc m
    if upTest u v m acc' ∧ m * u' / v' ≤ acc'.log2 + w then baseGo3 u v u' v' w f acc' (m + 1)
    else false

theorem baseGo3_spec (u v u' v' w : ℕ) : ∀ f m,
    baseGo3 u v u' v' w f (lcmUpto m) (m + 1) = true →
    ∀ j, m < j → j ≤ m + f →
      lcmUpto j ^ 8 < 2 ^ (j * u * 8 / v) ∧ 2 ^ (j * u' / v') ≤ 2 ^ w * lcmUpto j := by
  intro f
  induction f with
  | zero => intro m _ j h1 h2; omega
  | succ f ih =>
    intro m hgo j h1 h2
    simp only [baseGo3] at hgo
    rw [← Cert.lcmUpto_succ] at hgo
    by_cases hc : upTest u v (m + 1) (lcmUpto (m + 1)) = true ∧
        (m + 1) * u' / v' ≤ (lcmUpto (m + 1)).log2 + w
    · rw [if_pos hc] at hgo
      rcases Nat.lt_or_ge (m + 1) j with hj | hj
      · exact ih (m + 1) hgo j hj (by omega)
      · rw [show j = m + 1 by omega]
        have h0 : lcmUpto (m + 1) ≠ 0 := lcmUpto_ne_zero _
        refine ⟨upTest_spec u v (m + 1) _ h0 hc.1, ?_⟩
        have hl : 2 ^ (lcmUpto (m + 1)).log2 ≤ lcmUpto (m + 1) := Nat.log2_self_le h0
        calc 2 ^ ((m + 1) * u' / v') ≤ 2 ^ ((lcmUpto (m + 1)).log2 + w) :=
              Nat.pow_le_pow_right (by norm_num) hc.2
          _ = 2 ^ w * 2 ^ (lcmUpto (m + 1)).log2 := by rw [pow_add, mul_comm]
          _ ≤ 2 ^ w * lcmUpto (m + 1) := Nat.mul_le_mul_left _ hl
    · rw [if_neg hc] at hgo; exact absurd hgo (by simp)

/-- Both base bounds from a successful finer run. -/
theorem base3_of_go (u v u' v' w M₀ : ℕ) (hv' : 0 < v')
    (hgo : baseGo3 u v u' v' w M₀ 1 1 = true) (g gl C : ℝ) (hgl : 0 ≤ gl)
    (hg : (u : ℝ) / v * Real.log 2 ≤ g) (hgl' : gl ≤ (u' : ℝ) / v' * Real.log 2)
    (hC : ((w : ℝ) + 1) * Real.log 2 ≤ C) :
    ∀ M ≤ M₀, Real.log (lcmUpto M : ℝ) ≤ g * M ∧ gl * M - C ≤ Real.log (lcmUpto M : ℝ) := by
  intro M hM
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp only [lcmUpto, Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by norm_num),
      Finset.lcm_empty, Nat.cast_one, Real.log_one, Nat.cast_zero, mul_zero, zero_sub]
    constructor
    · norm_num
    · have : 0 ≤ C := le_trans (by positivity) hC
      linarith
  have h0 : lcmUpto 0 = 1 := by simp [lcmUpto]
  have hspec := baseGo3_spec u v u' v' w M₀ 0 (by rw [h0]; exact hgo) M hMpos (by omega)
  have hpos : (0 : ℝ) < (lcmUpto M : ℝ) := by exact_mod_cast lcmUpto_pos _
  have hMR : (0 : ℝ) ≤ M := by positivity
  constructor
  · have hR : (lcmUpto M : ℝ) ^ 8 ≤ (2 : ℝ) ^ (M * u * 8 / v) := by exact_mod_cast hspec.1.le
    have hl := Real.log_le_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hl
    have hfl : ((M * u * 8 / v : ℕ) : ℝ) ≤ (M : ℝ) * u * 8 / v := by
      have := Nat.cast_div_le (α := ℝ) (m := M * u * 8) (n := v)
      push_cast at this; exact this
    have h1 : (8 : ℝ) * Real.log (lcmUpto M : ℝ) ≤ (M : ℝ) * u * 8 / v * Real.log 2 := by
      push_cast at hl
      exact hl.trans (mul_le_mul_of_nonneg_right hfl hl2.le)
    have h2 : (M : ℝ) * u * 8 / v * Real.log 2 = 8 * (M * ((u : ℝ) / v * Real.log 2)) := by ring
    have h3 : M * ((u : ℝ) / v * Real.log 2) ≤ M * g := mul_le_mul_of_nonneg_left hg hMR
    nlinarith
  · have hR : ((2 : ℝ) ^ (M * u' / v')) ≤ (2 : ℝ) ^ w * (lcmUpto M : ℝ) := by
      exact_mod_cast hspec.2
    have hl := Real.log_le_log (by positivity) hR
    rw [Real.log_mul (by positivity) hpos.ne', Real.log_pow, Real.log_pow] at hl
    have hfl : (M : ℝ) * u' / v' - 1 ≤ ((M * u' / v' : ℕ) : ℝ) := by
      have hv'R : (0 : ℝ) < v' := by exact_mod_cast hv'
      have := Nat.lt_floor_add_one ((M : ℝ) * u' / v')
      rw [show ((M : ℝ) * u' / v') = (((M * u' : ℕ) : ℝ) / (v' : ℝ)) by push_cast; ring,
        Nat.floor_div_eq_div] at this
      push_cast at this ⊢
      linarith
    have h1 : gl * M ≤ (M : ℝ) * u' / v' * Real.log 2 := by
      calc gl * M ≤ (u' : ℝ) / v' * Real.log 2 * M := mul_le_mul_of_nonneg_right hgl' hMR
        _ = (M : ℝ) * u' / v' * Real.log 2 := by ring
    have h2 := mul_le_mul_of_nonneg_right hfl hl2.le
    nlinarith

end CollatzMoonshot.FrontA.ChebyshevCert
