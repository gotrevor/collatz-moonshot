/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.ChebyshevCert

/-!
# Refined (Sylvester-type) Chebyshev certificates

`ChebyshevCert` charges the whole deficit `(D − F)⁺` of a weight vector above its reach `x0` at
once: `ψ(x) ≤ T(x) + ψ(x/x0)`.  Here the deficit is charged point by point below a cut `Y`:

`D·ψ(x) ≤ T(x) + Σ_{1 ≤ y < Y} s_y·(ψ(x/y) − ψ(x/(y+1))) + D·ψ(x/Y)`,  `s_y ≥ (D − F(y))⁺`,

and `ψ(x/(y+1))` is bounded **below**.  The lower bound comes from a *lower certificate*
(`F ≤ D` everywhere, so `T(x) ≤ D·ψ(x)`; Chebyshev's ratio gives `0.92129`).

* `Cert.LowOk`, `Cert.low_dvd`, `Cert.low_log_step`, `Cert.log_ratio_ge`, `Cert.log_G_ge`,
  `Cert.log_lcm_ge` — the lower side.
* `Cert.RefOk`, `Cert.ref_floor_nat`, `Cert.ref_dvd`, `Cert.ref_log_step` — the refined upper
  divisibility `lcm(M)^D·∏(M/nᵢ)!^{aᵢ⁻}·∏_y lcm(⌊M/(y+1)⌋)^{s_y}
  ∣ ∏(M/nᵢ)!^{aᵢ⁺}·∏_y lcm(⌊M/y⌋)^{s_y}·lcm(⌊M/Y⌋)^D`
  (Legendre: `#{j : ⌊M/p^j⌋ = y} = v_p lcm(⌊M/y⌋) − v_p lcm(⌊M/(y+1)⌋)`).

Status: the per-point refinement does **not** beat the simple scheme with Chebyshev's lower rate
(linear-programming numerics); kept as a correct, reusable
tool (lower certificates; refined divisibility) for a future better lower rate.
-/

namespace CollatzMoonshot.FrontA.ChebyshevCert

open Nat Finset

namespace Cert

variable {k : ℕ} (c : Cert k)

theorem F_add' (hn : ∀ i, 0 < c.n i ∧ c.n i ∣ c.L)
    (hsum : ∑ i, c.a i * ((c.L / c.n i : ℕ) : ℤ) = 0) (q r : ℕ) :
    c.F (c.L * q + r) = c.F r := by
  unfold F
  have hdiv : ∀ i, (c.L * q + r) / c.n i = c.L / c.n i * q + r / c.n i := by
    intro i
    obtain ⟨hpos, m, hm⟩ := hn i
    rw [hm, Nat.mul_div_cancel_left m hpos,
      show c.n i * m * q + r = r + c.n i * (m * q) by ring, Nat.add_mul_div_left _ _ hpos]
    ring
  simp_rw [hdiv]
  simp only [Nat.cast_add, Nat.cast_mul, mul_add, Finset.sum_add_distrib]
  have h0 : ∑ i, c.a i * (((c.L / c.n i : ℕ) : ℤ) * (q : ℤ)) = 0 := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hsum, zero_mul]
  rw [h0, zero_add]

/-! ### Lower certificates -/

/-- Lower check: a certificate (`Ok`, any reach; `F ≥ 0`) with `F ≤ D` over one period. -/
def LowOk : Prop := c.Ok ∧ ∀ r < c.L, c.F r ≤ c.D

instance : Decidable c.LowOk := by unfold LowOk; infer_instance

theorem F_le (h : c.LowOk) (y : ℕ) : c.F y ≤ c.D := by
  have hL : 0 < c.L := by have := h.1.2.1; have := h.1.2.2.1; omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < c.L ∧ y = c.L * q + r :=
    ⟨y / c.L, y % c.L, Nat.mod_lt _ hL, (Nat.div_add_mod y c.L).symm⟩
  rw [c.F_add h.1]
  exact h.2 r hr

theorem low_floor_nat (h : c.LowOk) (y : ℕ) :
    ∑ i, c.ap i * (y / c.n i) ≤ ∑ i, c.am i * (y / c.n i) + c.D * (if 1 ≤ y then 1 else 0) := by
  have hF := c.F_le h y
  have hs := c.F_split y
  by_cases h1 : 1 ≤ y
  · rw [if_pos h1]; omega
  · have hy : y = 0 := by omega
    subst hy
    simp

theorem low_dvd (h : c.LowOk) (M : ℕ) :
    ∏ i, (M / c.n i)! ^ c.ap i ∣ lcmUpto M ^ c.D * ∏ i, (M / c.n i)! ^ c.am i := by
  have hPm : ∏ i, (M / c.n i)! ^ c.am i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hPp : ∏ i, (M / c.n i)! ^ c.ap i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hL1 : lcmUpto M ^ c.D ≠ 0 := pow_ne_zero _ (lcmUpto_ne_zero _)
  rw [← Nat.factorization_prime_le_iff_dvd hPp (mul_ne_zero hL1 hPm)]
  intro p hp
  have hp1 := hp.one_lt
  set b := Nat.log p M + 1 with hb
  have hfac : ∀ i, ((M / c.n i)!).factorization p = ∑ j ∈ Ico 1 b, M / c.n i / p ^ j := by
    intro i
    refine Nat.factorization_factorial hp ?_
    have := Nat.log_mono_right (b := p) (Nat.div_le_self M (c.n i))
    omega
  rw [Nat.factorization_mul hL1 hPm, Nat.factorization_pow,
    Nat.factorization_prod (fun i _ => pow_ne_zero _ (factorial_ne_zero _)),
    Nat.factorization_prod (fun i _ => pow_ne_zero _ (factorial_ne_zero _))]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow, factorization_lcmUpto _ hp,
    hfac]
  rw [← ChebyshevElem.sum_ite_pow_le p M b hp1 (by omega)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hpj : 0 < p ^ j := pow_pos (by omega) j
  have hfl := c.low_floor_nat h (M / p ^ j)
  have e1 : (if p ^ j ≤ M then 1 else 0) = (if 1 ≤ M / p ^ j then 1 else 0) := by
    simp only [Nat.one_le_div_iff hpj]
  have e3 : ∀ i, M / c.n i / p ^ j = M / p ^ j / c.n i := by
    intro i
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  simp only [e1, e3]
  linarith

/-- `Σ aᵢ log ⌊M/nᵢ⌋! ≤ D·log lcm(1..M)`. -/
theorem low_log_step (h : c.LowOk) (M : ℕ) :
    ∑ i, (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
      ≤ (c.D : ℝ) * Real.log (lcmUpto M : ℝ) + ∑ i, (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ) := by
  have hd := Nat.le_of_dvd (by
      have := lcmUpto_pos M
      have : 0 < ∏ i, (M / c.n i)! ^ c.am i :=
        Finset.prod_pos fun i _ => pow_pos (factorial_pos _) _
      positivity) (c.low_dvd h M)
  have hdR : ((∏ i, (M / c.n i)! ^ c.ap i : ℕ) : ℝ)
      ≤ ((lcmUpto M ^ c.D * ∏ i, (M / c.n i)! ^ c.am i : ℕ) : ℝ) := by
    exact_mod_cast hd
  have f : ∀ m : ℕ, (0 : ℝ) < (m ! : ℝ) := fun m => by exact_mod_cast factorial_pos m
  have hpos : (0 : ℝ) < ((∏ i, (M / c.n i)! ^ c.ap i : ℕ) : ℝ) := by
    push_cast
    exact Finset.prod_pos fun i _ => pow_pos (f _) _
  have hlog := Real.log_le_log hpos hdR
  have l1 : (0 : ℝ) < (lcmUpto M : ℝ) := by exact_mod_cast lcmUpto_pos _
  push_cast at hlog
  rw [Real.log_mul (pow_pos l1 _).ne'
      (Finset.prod_pos fun i _ => pow_pos (f _) _).ne',
    Real.log_pow,
    Real.log_prod (fun i _ => (pow_pos (f _) _).ne'),
    Real.log_prod (fun i _ => (pow_pos (f _) _).ne')] at hlog
  simp only [Real.log_pow] at hlog
  exact hlog

/-- One term of the factorial ratio, from below. -/
theorem term_ge (h : c.Ok) (M : ℕ) (hM : c.L ≤ M) (i : Fin k) :
    (Real.log M - 1) * (((c.ap i : ℝ) - c.am i) * (M / c.n i))
        + M / c.L * ((c.am i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i)
          - (c.ap i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i))
        - ((c.ap i : ℝ) + c.am i / 2) * Real.log M - c.am i
      ≤ (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        - (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ) := by
  obtain ⟨hpos, hdvd⟩ := h.1 i
  have hnL := c.n_le_L h i
  have hL : 0 < c.L := lt_of_lt_of_le hpos hnL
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

/-- **The factorial ratio from below**, for `M ≥ L`. -/
theorem log_ratio_ge (h : c.Ok) (M : ℕ) (hM : c.L ≤ M) :
    M / c.L * (Real.log c.Gm - Real.log c.Gp)
        - (∑ i, ((c.ap i : ℝ) + c.am i / 2)) * Real.log M - ∑ i, (c.am i : ℝ)
      ≤ ∑ i, (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        - ∑ i, (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => c.term_ge h M hM i)
  have hz := c.sum_a_div h M
  simp_rw [← c.ap_sub_am_real] at hz
  rw [c.log_Gm h, c.log_Gp h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hz, mul_zero, zero_add]

/-- `P/Q ≤ log G⁻ − log G⁺` from one integer comparison (`e < 2.7182818286`). -/
theorem log_G_ge (h : c.Ok) (P Q : ℕ) (hQ : 0 < Q)
    (hG : c.Gp ^ Q * 27182818286 ^ P ≤ c.Gm ^ Q * 10 ^ (10 * P)) :
    (P : ℝ) / Q ≤ Real.log c.Gm - Real.log c.Gp := by
  have hGp : (0 : ℝ) < c.Gp := by exact_mod_cast c.Gp_pos h
  have hGm : (0 : ℝ) < c.Gm := by exact_mod_cast c.Gm_pos h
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

/-- **Lower Chebyshev bound from a lower certificate**, for `M ≥ L`:
`D·log lcm(1..M) ≥ M·P/(QL) − β'·log M − γ'`. -/
theorem log_lcm_ge (h : c.LowOk) (P Q : ℕ) (hQ : 0 < Q)
    (hG : c.Gp ^ Q * 27182818286 ^ P ≤ c.Gm ^ Q * 10 ^ (10 * P)) (M : ℕ) (hM : c.L ≤ M) :
    M * ((P : ℝ) / Q / c.L) - (∑ i, ((c.ap i : ℝ) + c.am i / 2)) * Real.log M
        - ∑ i, (c.am i : ℝ)
      ≤ (c.D : ℝ) * Real.log (lcmUpto M : ℝ) := by
  have h1 := c.low_log_step h M
  have h2 := c.log_ratio_ge h.1 M hM
  have h3 := c.log_G_ge h.1 P Q hQ hG
  have hL : (0 : ℝ) < c.L := by
    have := h.1.2.1; have := h.1.2.2.1
    exact_mod_cast (show 0 < c.L by omega)
  have hML : (0 : ℝ) ≤ M / c.L := by positivity
  have h4 : M * ((P : ℝ) / Q / c.L) ≤ M / c.L * (Real.log c.Gm - Real.log c.Gp) := by
    calc M * ((P : ℝ) / Q / c.L) = M / c.L * ((P : ℝ) / Q) := by ring
      _ ≤ M / c.L * (Real.log c.Gm - Real.log c.Gp) := mul_le_mul_of_nonneg_left h3 hML
  linarith

/-! ### Refined upper certificates -/

/-- Refined upper check, with deficits `s y` for `1 ≤ y < Y`: a certificate (`Ok`: `F ≥ 0` on a
period) with `D ≤ F(y) + s(y)` on `[1, Y)` and `s 1 = 0`. -/
def RefOk (s : ℕ → ℕ) (Y : ℕ) : Prop :=
  c.Ok ∧ 2 ≤ Y ∧ s 1 = 0 ∧ ∀ y < Y, 1 ≤ y → (c.D : ℤ) ≤ c.F y + s y

instance (s : ℕ → ℕ) (Y : ℕ) : Decidable (c.RefOk s Y) := by unfold RefOk; infer_instance

theorem ref_floor_nat {s : ℕ → ℕ} {Y : ℕ} (h : c.RefOk s Y) (z : ℕ) :
    c.D * (if 1 ≤ z then 1 else 0) + ∑ i, c.am i * (z / c.n i)
      ≤ ∑ i, c.ap i * (z / c.n i) + (if 1 ≤ z ∧ z < Y then s z else 0)
        + c.D * (if Y ≤ z then 1 else 0) := by
  have hF := c.F_floor h.1 z
  have hsp := c.F_split z
  set P := ∑ i, c.ap i * (z / c.n i)
  set Q := ∑ i, c.am i * (z / c.n i)
  by_cases h1 : 1 ≤ z
  · by_cases h2 : z < Y
    · rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg (by omega)]
      have := h.2.2.2 z h2 h1
      omega
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
      omega
  · have hz : z = 0 := by omega
    have hQ : Q = 0 := by simp only [Q, hz, Nat.zero_div, mul_zero, Finset.sum_const_zero]
    rw [if_neg h1, hQ]
    omega

theorem telescope (s : ℕ → ℕ) (Y z : ℕ) :
    ∑ y ∈ Ico 1 Y, s y * (if y ≤ z then 1 else 0)
      = ∑ y ∈ Ico 1 Y, s y * (if y + 1 ≤ z then 1 else 0)
        + (if 1 ≤ z ∧ z < Y then s z else 0) := by
  have e : ∀ y, s y * (if y ≤ z then 1 else 0)
      = s y * (if y + 1 ≤ z then 1 else 0) + (if z = y then s y else 0) := by
    intro y
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, Finset.sum_ite_eq]
  congr 1
  simp only [Finset.mem_Ico]

theorem log_eq_sum_ite (p M z b : ℕ) (hp : 1 < p) (hz : 1 ≤ z) (hb : Nat.log p M < b) :
    Nat.log p (M / z) = ∑ j ∈ Ico 1 b, if z ≤ M / p ^ j then 1 else 0 := by
  rw [← ChebyshevElem.sum_ite_pow_le p (M / z) b hp
    (lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self M z)) hb)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpj : 0 < p ^ j := pow_pos (by omega) j
  have : p ^ j ≤ M / z ↔ z ≤ M / p ^ j := by
    rw [Nat.le_div_iff_mul_le hz, Nat.le_div_iff_mul_le hpj, mul_comm]
  simp only [this]

/-- **Refined divisibility.** -/
theorem ref_dvd {s : ℕ → ℕ} {Y : ℕ} (h : c.RefOk s Y) (M : ℕ) :
    lcmUpto M ^ c.D * (∏ i, (M / c.n i)! ^ c.am i)
        * (∏ y ∈ Ico 1 Y, lcmUpto (M / (y + 1)) ^ s y)
      ∣ (∏ i, (M / c.n i)! ^ c.ap i) * (∏ y ∈ Ico 1 Y, lcmUpto (M / y) ^ s y)
        * lcmUpto (M / Y) ^ c.D := by
  have hPm : ∏ i, (M / c.n i)! ^ c.am i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hPp : ∏ i, (M / c.n i)! ^ c.ap i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hS1 : ∏ y ∈ Ico 1 Y, lcmUpto (M / (y + 1)) ^ s y ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y _ => pow_ne_zero _ (lcmUpto_ne_zero _)
  have hS2 : ∏ y ∈ Ico 1 Y, lcmUpto (M / y) ^ s y ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y _ => pow_ne_zero _ (lcmUpto_ne_zero _)
  have hL1 : lcmUpto M ^ c.D ≠ 0 := pow_ne_zero _ (lcmUpto_ne_zero _)
  have hL2 : lcmUpto (M / Y) ^ c.D ≠ 0 := pow_ne_zero _ (lcmUpto_ne_zero _)
  rw [← Nat.factorization_prime_le_iff_dvd (mul_ne_zero (mul_ne_zero hL1 hPm) hS1)
    (mul_ne_zero (mul_ne_zero hPp hS2) hL2)]
  intro p hp
  have hp1 := hp.one_lt
  have hY : 2 ≤ Y := h.2.1
  set b := Nat.log p M + 1 with hb
  have hfac : ∀ i, ((M / c.n i)!).factorization p = ∑ j ∈ Ico 1 b, M / c.n i / p ^ j := by
    intro i
    refine Nat.factorization_factorial hp ?_
    have := Nat.log_mono_right (b := p) (Nat.div_le_self M (c.n i))
    omega
  rw [Nat.factorization_mul (mul_ne_zero hL1 hPm) hS1, Nat.factorization_mul hL1 hPm,
    Nat.factorization_mul (mul_ne_zero hPp hS2) hL2, Nat.factorization_mul hPp hS2,
    Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_prod (fun i _ => pow_ne_zero _ (factorial_ne_zero _)),
    Nat.factorization_prod (fun i _ => pow_ne_zero _ (factorial_ne_zero _)),
    Nat.factorization_prod (fun y _ => pow_ne_zero _ (lcmUpto_ne_zero _)),
    Nat.factorization_prod (fun y _ => pow_ne_zero _ (lcmUpto_ne_zero _))]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow, factorization_lcmUpto _ hp,
    hfac]
  have hlb : Nat.log p M < b := by omega
  have e1 : Nat.log p M = ∑ j ∈ Ico 1 b, if 1 ≤ M / p ^ j then 1 else 0 := by
    have := log_eq_sum_ite p M 1 b hp1 le_rfl hlb
    rwa [Nat.div_one] at this
  have e2 : Nat.log p (M / Y) = ∑ j ∈ Ico 1 b, if Y ≤ M / p ^ j then 1 else 0 :=
    log_eq_sum_ite p M Y b hp1 (by omega) hlb
  have e3 : ∑ y ∈ Ico 1 Y, s y * Nat.log p (M / y)
      = ∑ y ∈ Ico 1 Y, s y * ∑ j ∈ Ico 1 b, (if y ≤ M / p ^ j then 1 else 0) :=
    Finset.sum_congr rfl fun y hy => by
      rw [log_eq_sum_ite p M y b hp1 (Finset.mem_Ico.mp hy).1 hlb]
  have e4 : ∑ y ∈ Ico 1 Y, s y * Nat.log p (M / (y + 1))
      = ∑ y ∈ Ico 1 Y, s y * ∑ j ∈ Ico 1 b, (if y + 1 ≤ M / p ^ j then 1 else 0) :=
    Finset.sum_congr rfl fun y _ => by
      rw [log_eq_sum_ite p M (y + 1) b hp1 (by omega) hlb]
  rw [e1, e2, e3, e4]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ),
    Finset.sum_comm (s := Ico 1 Y), Finset.sum_comm (s := Ico 1 Y)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hfl := c.ref_floor_nat h (M / p ^ j)
  have ht := telescope s Y (M / p ^ j)
  have e5 : ∀ i, M / c.n i / p ^ j = M / p ^ j / c.n i := by
    intro i
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  simp only [e5]
  omega

/-- The refined divisibility in logarithms. -/
theorem ref_log_step {s : ℕ → ℕ} {Y : ℕ} (h : c.RefOk s Y) (M : ℕ) :
    (c.D : ℝ) * Real.log (lcmUpto M : ℝ) + ∑ i, (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        + ∑ y ∈ Ico 1 Y, (s y : ℝ) * Real.log (lcmUpto (M / (y + 1)) : ℝ)
      ≤ ∑ i, (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        + ∑ y ∈ Ico 1 Y, (s y : ℝ) * Real.log (lcmUpto (M / y) : ℝ)
        + (c.D : ℝ) * Real.log (lcmUpto (M / Y) : ℝ) := by
  have f : ∀ m : ℕ, (0 : ℝ) < (m ! : ℝ) := fun m => by exact_mod_cast factorial_pos m
  have l : ∀ m : ℕ, (0 : ℝ) < (lcmUpto m : ℝ) := fun m => by exact_mod_cast lcmUpto_pos m
  have hPm : ∏ i, (M / c.n i)! ^ c.am i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hPp : ∏ i, (M / c.n i)! ^ c.ap i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hS1 : ∏ y ∈ Ico 1 Y, lcmUpto (M / (y + 1)) ^ s y ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y _ => pow_ne_zero _ (lcmUpto_ne_zero _)
  have hS2 : ∏ y ∈ Ico 1 Y, lcmUpto (M / y) ^ s y ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y _ => pow_ne_zero _ (lcmUpto_ne_zero _)
  have hL1 : lcmUpto M ^ c.D ≠ 0 := pow_ne_zero _ (lcmUpto_ne_zero _)
  have hL2 : lcmUpto (M / Y) ^ c.D ≠ 0 := pow_ne_zero _ (lcmUpto_ne_zero _)
  have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hPp hS2) hL2))
    (c.ref_dvd h M)
  have hdR := (Nat.cast_le (α := ℝ)).mpr hd
  have hpos : (0 : ℝ) < ((lcmUpto M ^ c.D * (∏ i, (M / c.n i)! ^ c.am i)
      * (∏ y ∈ Ico 1 Y, lcmUpto (M / (y + 1)) ^ s y) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hL1 hPm) hS1)
  have hlog := Real.log_le_log hpos hdR
  push_cast at hlog
  have p1 : (0 : ℝ) < ∏ i, ((M / c.n i)! : ℝ) ^ c.am i :=
    Finset.prod_pos fun i _ => pow_pos (f _) _
  have p2 : (0 : ℝ) < ∏ i, ((M / c.n i)! : ℝ) ^ c.ap i :=
    Finset.prod_pos fun i _ => pow_pos (f _) _
  have p3 : (0 : ℝ) < ∏ y ∈ Ico 1 Y, (lcmUpto (M / (y + 1)) : ℝ) ^ s y :=
    Finset.prod_pos fun y _ => pow_pos (l _) _
  have p4 : (0 : ℝ) < ∏ y ∈ Ico 1 Y, (lcmUpto (M / y) : ℝ) ^ s y :=
    Finset.prod_pos fun y _ => pow_pos (l _) _
  rw [Real.log_mul (mul_pos (pow_pos (l M) _) p1).ne' p3.ne',
    Real.log_mul (pow_pos (l M) _).ne' p1.ne',
    Real.log_mul (mul_pos p2 p4).ne' (pow_pos (l _) _).ne',
    Real.log_mul p2.ne' p4.ne',
    Real.log_pow, Real.log_pow,
    Real.log_prod (fun i _ => (pow_pos (f _) _).ne'),
    Real.log_prod (fun i _ => (pow_pos (f _) _).ne'),
    Real.log_prod (fun y _ => (pow_pos (l _) _).ne'),
    Real.log_prod (fun y _ => (pow_pos (l _) _).ne')] at hlog
  simp only [Real.log_pow] at hlog
  linarith

/-- **Refined Chebyshev-type upper bound.**  Given a lower bound `log lcm(1..z) ≥ k z − c₁` for
all `z`, a base range `M ≤ M₀`, and the margin
`β log M₀ + γ + S₀(k + c₁) ≤ (D g − D g/Y − P/(QL) − W)·M₀` with
`W ≥ Σ_y s_y (g/y − k/(y+1))`, `S₀ ≥ Σ_y s_y`: `log lcm(1..M) ≤ g·M` for all `M`. -/
theorem log_lcm_le_ref {s : ℕ → ℕ} {Y : ℕ} (h : c.RefOk s Y) (hD : 0 < c.D) (P Q : ℕ)
    (hQ : 0 < Q) (hG : c.Gm ^ Q * 10 ^ (10 * P) ≤ c.Gp ^ Q * 27182818283 ^ P)
    (g kk c₁ : ℝ) (hg : 0 ≤ g) (hk : 0 ≤ kk) (hc₁ : 0 ≤ c₁)
    (hlow : ∀ z : ℕ, kk * z - c₁ ≤ Real.log (lcmUpto z : ℝ))
    (M₀ : ℕ) (hLM : c.L ≤ M₀)
    (hbase : ∀ M ≤ M₀, Real.log (lcmUpto M : ℝ) ≤ g * M)
    (W S₀ : ℝ) (hW : ∑ y ∈ Ico 1 Y, (s y : ℝ) * (g / y - kk / (y + 1)) ≤ W)
    (hS : ∑ y ∈ Ico 1 Y, (s y : ℝ) ≤ S₀)
    (hκ : (∑ i, ((c.ap i : ℝ) / 2 + c.am i)) / M₀
      ≤ c.D * g - c.D * g / Y - (P : ℝ) / Q / c.L - W)
    (hmarg : (∑ i, ((c.ap i : ℝ) / 2 + c.am i)) * Real.log M₀ + ∑ i, (c.ap i : ℝ)
        + S₀ * (kk + c₁)
      ≤ (c.D * g - c.D * g / Y - (P : ℝ) / Q / c.L - W) * M₀) :
    ∀ M, Real.log (lcmUpto M : ℝ) ≤ g * M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  rcases le_or_gt M M₀ with hsmall | hbig
  · exact hbase M hsmall
  have hL : 0 < c.L := by have := h.1.2.1; have := h.1.2.2.1; omega
  have hM0pos : 0 < M₀ := lt_of_lt_of_le hL hLM
  have hY2 : 2 ≤ Y := h.2.1
  have hstep := c.ref_log_step h M
  have hrat := c.log_ratio_le h.1 M (hLM.trans hbig.le)
  have hGl := c.log_G_le h.1 P Q hQ hG
  set β := ∑ i, ((c.ap i : ℝ) / 2 + c.am i) with hβ
  set γ := ∑ i, (c.ap i : ℝ) with hγ
  set α := (P : ℝ) / Q / c.L with hα
  have hLR : (0 : ℝ) < c.L := by exact_mod_cast hL
  have hML : (0 : ℝ) ≤ M / c.L := by positivity
  have hrat' : ∑ i, (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
      - ∑ i, (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ) ≤ M * α + β * Real.log M + γ := by
    have : M / c.L * (Real.log c.Gm - Real.log c.Gp) ≤ M * α := by
      calc M / c.L * (Real.log c.Gm - Real.log c.Gp) ≤ M / c.L * ((P : ℝ) / Q) :=
            mul_le_mul_of_nonneg_left hGl hML
        _ = M * α := by rw [hα]; ring
    linarith
  -- the deficit terms
  have hMR : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le hM0pos hbig.le)
  have hyterm : ∀ y ∈ Ico 1 Y, (s y : ℝ) * Real.log (lcmUpto (M / y) : ℝ)
      - (s y : ℝ) * Real.log (lcmUpto (M / (y + 1)) : ℝ)
      ≤ (s y : ℝ) * (g / y - kk / (y + 1)) * M + (s y : ℝ) * (kk + c₁) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Ico.mp hy).1
    rcases Nat.eq_or_lt_of_le hy1 with rfl | hy2
    · rw [h.2.2.1]; simp
    have hyR : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    have hlt : M / y < M := Nat.div_lt_self (by omega) hy2
    have hup : Real.log (lcmUpto (M / y) : ℝ) ≤ g * ((M : ℝ) / y) := by
      have := ih _ hlt
      have hc : ((M / y : ℕ) : ℝ) ≤ (M : ℝ) / y := Nat.cast_div_le
      nlinarith
    have hfl : (M : ℝ) / (y + 1) - 1 ≤ ((M / (y + 1) : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((M : ℝ) / ((y + 1 : ℕ) : ℝ))
      rw [Nat.floor_div_eq_div] at this
      push_cast at this
      linarith
    have hlo : kk * ((M : ℝ) / (y + 1) - 1) - c₁ ≤ Real.log (lcmUpto (M / (y + 1)) : ℝ) := by
      have := hlow (M / (y + 1))
      nlinarith
    have hs0 : (0 : ℝ) ≤ s y := by positivity
    have e : (s y : ℝ) * (g / y - kk / (y + 1)) * M + (s y : ℝ) * (kk + c₁)
        = (s y : ℝ) * (g * ((M : ℝ) / y) - (kk * ((M : ℝ) / (y + 1) - 1) - c₁)) := by
      field_simp; ring
    rw [e, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hs0
  have hsum := Finset.sum_le_sum hyterm
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have e1 : ∑ y ∈ Ico 1 Y, (s y : ℝ) * (g / y - kk / (y + 1)) * M
      = (∑ y ∈ Ico 1 Y, (s y : ℝ) * (g / y - kk / (y + 1))) * M := (Finset.sum_mul _ _ _).symm
  have hWM : (∑ y ∈ Ico 1 Y, (s y : ℝ) * (g / y - kk / (y + 1))) * M ≤ W * M :=
    mul_le_mul_of_nonneg_right hW hMR.le
  have hSk : ∑ y ∈ Ico 1 Y, (s y : ℝ) * (kk + c₁) ≤ S₀ * (kk + c₁) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hS (by linarith)
  -- the top term
  have hYlt : M / Y < M := Nat.div_lt_self (by omega) (by omega)
  have hDR : (0 : ℝ) < c.D := by exact_mod_cast hD
  have hYR : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have htop : (c.D : ℝ) * Real.log (lcmUpto (M / Y) : ℝ) ≤ c.D * g / Y * M := by
    have := ih _ hYlt
    have hc : ((M / Y : ℕ) : ℝ) ≤ (M : ℝ) / Y := Nat.cast_div_le
    have h2 : (c.D : ℝ) * Real.log (lcmUpto (M / Y) : ℝ) ≤ c.D * (g * ((M : ℝ) / Y)) := by
      apply mul_le_mul_of_nonneg_left _ hDR.le
      nlinarith
    calc (c.D : ℝ) * Real.log (lcmUpto (M / Y) : ℝ) ≤ c.D * (g * ((M : ℝ) / Y)) := h2
      _ = c.D * g / Y * M := by ring
  -- margin
  have hM0R : (0 : ℝ) < M₀ := by exact_mod_cast hM0pos
  have hMM : (M₀ : ℝ) ≤ M := by exact_mod_cast hbig.le
  have hlogM : Real.log M ≤ Real.log M₀ + M / M₀ - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hMR hM0R)
    rw [Real.log_div hMR.ne' hM0R.ne'] at this
    linarith
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun i _ => by positivity
  set κ := (c.D : ℝ) * g - c.D * g / Y - α - W with hκdef
  have hκ0 : 0 ≤ κ - β / M₀ := by linarith
  have hlin : (κ - β / M₀) * M₀ ≤ (κ - β / M₀) * M := mul_le_mul_of_nonneg_left hMM hκ0
  have hβM : β / M₀ * M₀ = β := by field_simp
  have hβM' : β * (M / M₀) = β / M₀ * M := by ring
  have hlogβ := mul_le_mul_of_nonneg_left hlogM hβ0
  have hκM : κ * M = c.D * g * M - c.D * g / Y * M - α * M - W * M := by rw [hκdef]; ring
  have hDgM : (c.D : ℝ) * (g * M) = c.D * g * M := by ring
  have key : (c.D : ℝ) * Real.log (lcmUpto M : ℝ) ≤ c.D * (g * M) := by
    linarith
  exact le_of_mul_le_mul_left key hDR

end Cert

end CollatzMoonshot.FrontA.ChebyshevCert
