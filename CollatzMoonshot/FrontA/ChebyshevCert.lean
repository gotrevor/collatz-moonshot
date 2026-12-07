/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.ChebyshevElementary

/-!
# Chebyshev-type certificates: `lcm(1..N) ≤ e^(gN)` from a finite weight vector

The unconditional exponent of the two-log measure is set by the rate `g` of an
unconditional bound `lcm(1..N) ≤ C·e^(gN)`; Chebyshev's ratio (`ChebyshevElementary`) gives
`g = 1.10667`.  This file proves the bound for **any** Chebyshev-type weight vector
`ν = Σ aᵢ δ_{nᵢ}` that passes a finite check, in the classical way:

* `F(y) = Σ aᵢ ⌊y/nᵢ⌋` is `L`-periodic when `Σ aᵢ L/nᵢ = 0` (`Cert.F_add`), so `F ≥ 0` and
  `F ≥ D` on `[1, x0)` follow from a check over one period (`Cert.F_floor`);
* Legendre's formula turns this into the divisibility
  `lcm(1..M)^D · ∏ (⌊M/nᵢ⌋!)^{aᵢ⁻} ∣ lcm(1..⌊M/x0⌋)^D · ∏ (⌊M/nᵢ⌋!)^{aᵢ⁺}` (`Cert.dvd`);
* Stirling at the real points `M/nᵢ` bounds the factorial ratio by
  `M·A + (Σ aᵢ⁺/2 + aᵢ⁻)·log M + Σ aᵢ⁺` with `A = −Σ aᵢ log nᵢ / nᵢ` (`Cert.log_ratio_le`);
  `L·A = log G⁻ − log G⁺` for explicit integers `G±`, bounded by one integer comparison;
* a strong induction `M ↦ ⌊M/x0⌋` above a computed base range (`Cert.log_lcm_le`).

Instance: a weight vector of period `L = 2310` with all `aᵢ = ±1`, found offline by linear
programming: `A = 0.99853…`, `x0 = 15`, rate `A·15/14 = 1.06985…`.
Result: **`lcmUpto_le_cert2310 : lcmUpto N ≤ e^(1.071 N)` for every `N`** (constant `1`).
-/

namespace CollatzMoonshot.FrontA.ChebyshevCert

open Nat Finset

/-- A Chebyshev-type weight vector `ν = Σ aᵢ δ_{nᵢ}` with period `L`, reach `x0` and unit `D`. -/
structure Cert (k : ℕ) where
  n : Fin k → ℕ
  a : Fin k → ℤ
  L : ℕ
  x0 : ℕ
  D : ℕ

namespace Cert

variable {k : ℕ} (c : Cert k)

/-- `F(y) = Σ aᵢ ⌊y/nᵢ⌋`. -/
def F (y : ℕ) : ℤ := ∑ i, c.a i * ((y / c.n i : ℕ) : ℤ)

/-- Positive part of the weights. -/
def ap (i : Fin k) : ℕ := (c.a i).toNat

/-- Negative part of the weights. -/
def am (i : Fin k) : ℕ := (-c.a i).toNat

/-- The finite check: divisors of the period, `Σ aᵢ L/nᵢ = 0`, and `F ≥ 0`, `F ≥ D` on
`[1, x0)`, over one period. -/
def Ok : Prop :=
  (∀ i, 0 < c.n i ∧ c.n i ∣ c.L) ∧ 1 ≤ c.x0 ∧ c.x0 ≤ c.L ∧
  (∑ i, c.a i * ((c.L / c.n i : ℕ) : ℤ)) = 0 ∧
  ∀ r < c.L, 0 ≤ c.F r ∧ (1 ≤ r → r < c.x0 → (c.D : ℤ) ≤ c.F r)

instance : Decidable c.Ok := by unfold Ok; infer_instance

/-- `G⁺ = ∏ nᵢ^(aᵢ⁺·L/nᵢ)`. -/
def Gp : ℕ := ∏ i, c.n i ^ (c.ap i * (c.L / c.n i))

/-- `G⁻ = ∏ nᵢ^(aᵢ⁻·L/nᵢ)`. -/
def Gm : ℕ := ∏ i, c.n i ^ (c.am i * (c.L / c.n i))

theorem ap_sub_am (i : Fin k) : ((c.ap i : ℤ) - (c.am i : ℤ)) = c.a i :=
  Int.toNat_sub_toNat_neg (c.a i)

theorem ap_sub_am_real (i : Fin k) : ((c.ap i : ℝ) - (c.am i : ℝ)) = (c.a i : ℝ) := by
  have := c.ap_sub_am i
  exact_mod_cast this

/-! ### Periodicity and the floor inequality -/

theorem F_add (h : c.Ok) (q r : ℕ) : c.F (c.L * q + r) = c.F r := by
  obtain ⟨hn, -, -, hsum, -⟩ := h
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

theorem F_floor (h : c.Ok) (y : ℕ) :
    0 ≤ c.F y ∧ (1 ≤ y → y < c.x0 → (c.D : ℤ) ≤ c.F y) := by
  have hL : 0 < c.L := by have := h.2.1; have := h.2.2.1; omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < c.L ∧ y = c.L * q + r :=
    ⟨y / c.L, y % c.L, Nat.mod_lt _ hL, (Nat.div_add_mod y c.L).symm⟩
  have hc := h.2.2.2.2 r hr
  rw [F_add c h]
  refine ⟨hc.1, fun h1 h2 => ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [mul_zero, zero_add] at h1 h2
    exact hc.2 h1 h2
  · exfalso
    have : c.L ≤ c.L * q := Nat.le_mul_of_pos_right c.L hq
    have := h.2.2.1
    omega

theorem F_split (y : ℕ) :
    c.F y = ((∑ i, c.ap i * (y / c.n i) : ℕ) : ℤ) - ((∑ i, c.am i * (y / c.n i) : ℕ) : ℤ) := by
  unfold F
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul, c.ap_sub_am i]

/-- The floor inequality in `ℕ`, in the shape Legendre's formula needs. -/
theorem floor_nat (h : c.Ok) (y : ℕ) :
    c.D * (if 1 ≤ y then 1 else 0) + ∑ i, c.am i * (y / c.n i)
      ≤ c.D * (if c.x0 ≤ y then 1 else 0) + ∑ i, c.ap i * (y / c.n i) := by
  have hF := c.F_floor h y
  have hs := c.F_split y
  have hx0 := h.2.1
  set P := ∑ i, c.ap i * (y / c.n i)
  set Q := ∑ i, c.am i * (y / c.n i)
  by_cases h1 : 1 ≤ y
  · by_cases h2 : c.x0 ≤ y
    · rw [if_pos h1, if_pos h2]; omega
    · rw [if_pos h1, if_neg h2]
      have := hF.2 h1 (by omega)
      omega
  · have hy : y = 0 := by omega
    have hQ : Q = 0 := by
      simp only [Q, hy, Nat.zero_div, mul_zero, Finset.sum_const_zero]
    rw [if_neg h1, hQ]
    omega

/-! ### Legendre: the divisibility -/

theorem dvd (h : c.Ok) (M : ℕ) :
    lcmUpto M ^ c.D * ∏ i, (M / c.n i)! ^ c.am i
      ∣ lcmUpto (M / c.x0) ^ c.D * ∏ i, (M / c.n i)! ^ c.ap i := by
  have hPm : ∏ i, (M / c.n i)! ^ c.am i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hPp : ∏ i, (M / c.n i)! ^ c.ap i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factorial_ne_zero _)
  have hL1 : lcmUpto M ^ c.D ≠ 0 := pow_ne_zero _ (lcmUpto_ne_zero _)
  have hL2 : lcmUpto (M / c.x0) ^ c.D ≠ 0 := pow_ne_zero _ (lcmUpto_ne_zero _)
  rw [← Nat.factorization_prime_le_iff_dvd (mul_ne_zero hL1 hPm) (mul_ne_zero hL2 hPp)]
  intro p hp
  have hp1 := hp.one_lt
  have hx0 : 0 < c.x0 := h.2.1
  set b := Nat.log p M + 1 with hb
  have hfac : ∀ i, ((M / c.n i)!).factorization p = ∑ j ∈ Ico 1 b, M / c.n i / p ^ j := by
    intro i
    refine Nat.factorization_factorial hp ?_
    have := Nat.log_mono_right (b := p) (Nat.div_le_self M (c.n i))
    omega
  rw [Nat.factorization_mul hL1 hPm, Nat.factorization_mul hL2 hPp,
    Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_prod (fun i _ => pow_ne_zero _ (factorial_ne_zero _)),
    Nat.factorization_prod (fun i _ => pow_ne_zero _ (factorial_ne_zero _))]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow, factorization_lcmUpto _ hp,
    hfac]
  rw [← ChebyshevElem.sum_ite_pow_le p M b hp1 (by omega),
    ← ChebyshevElem.sum_ite_pow_le p (M / c.x0) b hp1
      (by have := Nat.log_mono_right (b := p) (Nat.div_le_self M c.x0); omega)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hpj : 0 < p ^ j := pow_pos (by omega) j
  have hfl := c.floor_nat h (M / p ^ j)
  have e1 : (if p ^ j ≤ M then 1 else 0) = (if 1 ≤ M / p ^ j then 1 else 0) := by
    simp only [Nat.one_le_div_iff hpj]
  have e2 : (if p ^ j ≤ M / c.x0 then 1 else 0) = (if c.x0 ≤ M / p ^ j then 1 else 0) := by
    have : p ^ j ≤ M / c.x0 ↔ c.x0 ≤ M / p ^ j := by
      rw [Nat.le_div_iff_mul_le hx0, Nat.le_div_iff_mul_le hpj, mul_comm]
    simp only [this]
  have e3 : ∀ i, M / c.n i / p ^ j = M / p ^ j / c.n i := by
    intro i
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  simp only [e1, e2, e3]
  exact hfl

/-! ### Real logarithms -/

theorem log_step (h : c.Ok) (M : ℕ) :
    (c.D : ℝ) * Real.log (lcmUpto M : ℝ) + ∑ i, (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ)
      ≤ (c.D : ℝ) * Real.log (lcmUpto (M / c.x0) : ℝ)
        + ∑ i, (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ) := by
  have hd := Nat.le_of_dvd (by
      have := lcmUpto_pos (M / c.x0)
      have : 0 < ∏ i, (M / c.n i)! ^ c.ap i :=
        Finset.prod_pos fun i _ => pow_pos (factorial_pos _) _
      positivity) (c.dvd h M)
  have hdR : ((lcmUpto M ^ c.D * ∏ i, (M / c.n i)! ^ c.am i : ℕ) : ℝ)
      ≤ ((lcmUpto (M / c.x0) ^ c.D * ∏ i, (M / c.n i)! ^ c.ap i : ℕ) : ℝ) := by
    exact_mod_cast hd
  have hpos : (0 : ℝ) < ((lcmUpto M ^ c.D * ∏ i, (M / c.n i)! ^ c.am i : ℕ) : ℝ) := by
    have := lcmUpto_pos M
    have : 0 < ∏ i, (M / c.n i)! ^ c.am i :=
      Finset.prod_pos fun i _ => pow_pos (factorial_pos _) _
    positivity
  have hlog := Real.log_le_log hpos hdR
  have f : ∀ m : ℕ, (0 : ℝ) < (m ! : ℝ) := fun m => by exact_mod_cast factorial_pos m
  have l1 : (0 : ℝ) < (lcmUpto M : ℝ) := by exact_mod_cast lcmUpto_pos _
  have l2 : (0 : ℝ) < (lcmUpto (M / c.x0) : ℝ) := by exact_mod_cast lcmUpto_pos _
  push_cast at hlog
  rw [Real.log_mul (pow_pos l1 _).ne'
      (Finset.prod_pos fun i _ => pow_pos (f _) _).ne',
    Real.log_mul (pow_pos l2 _).ne'
      (Finset.prod_pos fun i _ => pow_pos (f _) _).ne',
    Real.log_pow, Real.log_pow,
    Real.log_prod (fun i _ => (pow_pos (f _) _).ne'),
    Real.log_prod (fun i _ => (pow_pos (f _) _).ne')] at hlog
  simp only [Real.log_pow] at hlog
  exact hlog

/-! ### Stirling at real points -/

/-- `S(y) = y log y − y` is monotone past `1`: `S(m) ≤ S(y)` for `1 ≤ m ≤ y`. -/
theorem S_mono {m y : ℝ} (hm : 1 ≤ m) (hmy : m ≤ y) :
    m * Real.log m - m ≤ y * Real.log y - y := by
  have hm0 : 0 < m := by linarith
  have hy0 : 0 < y := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hy0 hm0)
  rw [Real.log_div hy0.ne' hm0.ne', inv_div] at h1
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  have h2 : y * (1 - m / y) = y - m := by field_simp
  have h3 : y * (1 - m / y) ≤ y * (Real.log y - Real.log m) :=
    mul_le_mul_of_nonneg_left h1 hy0.le
  nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hmy) hlm]

/-- `S(y) − S(m) ≤ (y − m)·log y` for `0 < m ≤ y`. -/
theorem S_sub_le {m y : ℝ} (hm : 0 < m) (hmy : m ≤ y) :
    (y * Real.log y - y) - (m * Real.log m - m) ≤ (y - m) * Real.log y := by
  have hy0 : 0 < y := lt_of_lt_of_le hm hmy
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy0 hm)
  rw [Real.log_div hy0.ne' hm.ne'] at h1
  have h2 : m * (y / m - 1) = y - m := by field_simp
  have h3 : m * (Real.log y - Real.log m) ≤ m * (y / m - 1) :=
    mul_le_mul_of_nonneg_left h1 hm.le
  nlinarith

/-- Upper Stirling at a real point: `log ⌊y⌋! ≤ y log y − y + ½ log y + 1`. -/
theorem log_factorial_le_real (m : ℕ) (y : ℝ) (hm : 1 ≤ m) (hmy : (m : ℝ) ≤ y) :
    Real.log (m ! : ℝ) ≤ y * Real.log y - y + Real.log y / 2 + 1 := by
  have h := ChebyshevElem.log_factorial_le m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS := S_mono hm1 hmy
  have hl := Real.log_le_log (by linarith) hmy
  linarith

/-- Lower Stirling at a real point: `y log y − y − log y ≤ log ⌊y⌋!` for `⌊y⌋ ≥ 1`. -/
theorem log_factorial_ge_real (m : ℕ) (y : ℝ) (hm : 1 ≤ m) (hmy : (m : ℝ) ≤ y)
    (hym : y < m + 1) :
    y * Real.log y - y - Real.log y ≤ Real.log (m ! : ℝ) := by
  have h := ChebyshevElem.log_factorial_ge m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS := S_sub_le (by linarith : (0 : ℝ) < m) hmy
  have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have h2pi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have : (y - m) * Real.log y ≤ Real.log y := by
    have : y - m ≤ 1 := by linarith
    nlinarith
  linarith

/-! ### The factorial ratio -/

theorem n_le_L (h : c.Ok) (i : Fin k) : c.n i ≤ c.L := by
  obtain ⟨hpos, hdvd⟩ := h.1 i
  have hL : 0 < c.L := by have := h.2.1; have := h.2.2.1; omega
  exact Nat.le_of_dvd hL hdvd

theorem sum_a_div (h : c.Ok) (M : ℝ) : ∑ i, (c.a i : ℝ) * (M / c.n i) = 0 := by
  have hL : (0 : ℝ) < c.L := by
    have := h.2.1; have := h.2.2.1
    exact_mod_cast (show 0 < c.L by omega)
  have hsum : ∑ i, (c.a i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) = 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h.2.2.2.1
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] using this
  have e : ∀ i, (c.a i : ℝ) * (M / c.n i) = M / c.L * ((c.a i : ℝ) * ((c.L / c.n i : ℕ) : ℝ)) := by
    intro i
    obtain ⟨hpos, hdvd⟩ := h.1 i
    have hn : (0 : ℝ) < c.n i := by exact_mod_cast hpos
    rw [Nat.cast_div hdvd hn.ne']
    field_simp
  simp_rw [e]
  rw [← Finset.mul_sum, hsum, mul_zero]


theorem n_pos (h : c.Ok) (i : Fin k) : (0 : ℝ) < c.n i := by
  exact_mod_cast (h.1 i).1

theorem Gp_pos (h : c.Ok) : 0 < c.Gp :=
  Finset.prod_pos fun i _ => pow_pos (h.1 i).1 _

theorem Gm_pos (h : c.Ok) : 0 < c.Gm :=
  Finset.prod_pos fun i _ => pow_pos (h.1 i).1 _

theorem log_Gp (h : c.Ok) : Real.log (c.Gp : ℝ)
    = ∑ i, (c.ap i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i : ℝ) := by
  unfold Gp
  push_cast
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (c.n_pos h i).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_pow]; push_cast; ring

theorem log_Gm (h : c.Ok) : Real.log (c.Gm : ℝ)
    = ∑ i, (c.am i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i : ℝ) := by
  unfold Gm
  push_cast
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (c.n_pos h i).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_pow]; push_cast; ring

/-- One term of the factorial ratio. -/
theorem term_le (h : c.Ok) (M : ℕ) (hM : c.L ≤ M) (i : Fin k) :
    (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ) - (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ)
      ≤ (Real.log M - 1) * (((c.ap i : ℝ) - c.am i) * (M / c.n i))
        + M / c.L * ((c.am i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i)
          - (c.ap i : ℝ) * ((c.L / c.n i : ℕ) : ℝ) * Real.log (c.n i))
        + ((c.ap i : ℝ) / 2 + c.am i) * Real.log M + c.ap i := by
  obtain ⟨hpos, hdvd⟩ := h.1 i
  have hnL := c.n_le_L h i
  have hL : 0 < c.L := lt_of_lt_of_le hpos hnL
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
  have hy1 : (1 : ℝ) ≤ y := le_trans (by exact_mod_cast hm1) hmy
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

/-- **The factorial ratio**, for `M ≥ L`:
`Σ aᵢ log ⌊M/nᵢ⌋! ≤ (M/L)·(log G⁻ − log G⁺) + (Σ aᵢ⁺/2 + aᵢ⁻)·log M + Σ aᵢ⁺`. -/
theorem log_ratio_le (h : c.Ok) (M : ℕ) (hM : c.L ≤ M) :
    ∑ i, (c.ap i : ℝ) * Real.log ((M / c.n i)! : ℝ)
        - ∑ i, (c.am i : ℝ) * Real.log ((M / c.n i)! : ℝ)
      ≤ M / c.L * (Real.log c.Gm - Real.log c.Gp)
        + (∑ i, ((c.ap i : ℝ) / 2 + c.am i)) * Real.log M + ∑ i, (c.ap i : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ => c.term_le h M hM i).trans (le_of_eq ?_)
  have hz := c.sum_a_div h M
  simp_rw [← c.ap_sub_am_real] at hz
  rw [c.log_Gm h, c.log_Gp h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hz, mul_zero, zero_add]

/-- `log G⁻ − log G⁺ ≤ P/Q` from one integer comparison (`e > 2.7182818283`). -/
theorem log_G_le (h : c.Ok) (P Q : ℕ) (hQ : 0 < Q)
    (hG : c.Gm ^ Q * 10 ^ (10 * P) ≤ c.Gp ^ Q * 27182818283 ^ P) :
    Real.log c.Gm - Real.log c.Gp ≤ (P : ℝ) / Q := by
  have hGp : (0 : ℝ) < c.Gp := by exact_mod_cast c.Gp_pos h
  have hGm : (0 : ℝ) < c.Gm := by exact_mod_cast c.Gm_pos h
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

/-- **One Chebyshev step**: for `M ≥ L`,
`D·log lcm(1..M) ≤ D·log lcm(1..⌊M/x0⌋) + M·P/(QL) + β·log M + γ`. -/
theorem log_lcm_step (h : c.Ok) (P Q : ℕ) (hQ : 0 < Q)
    (hG : c.Gm ^ Q * 10 ^ (10 * P) ≤ c.Gp ^ Q * 27182818283 ^ P) (M : ℕ) (hM : c.L ≤ M) :
    (c.D : ℝ) * Real.log (lcmUpto M : ℝ)
      ≤ (c.D : ℝ) * Real.log (lcmUpto (M / c.x0) : ℝ) + M * ((P : ℝ) / Q / c.L)
        + (∑ i, ((c.ap i : ℝ) / 2 + c.am i)) * Real.log M + ∑ i, (c.ap i : ℝ) := by
  have h1 := c.log_step h M
  have h2 := c.log_ratio_le h M hM
  have h3 := c.log_G_le h P Q hQ hG
  have hL : (0 : ℝ) < c.L := by
    have := h.2.1; have := h.2.2.1
    exact_mod_cast (show 0 < c.L by omega)
  have hML : (0 : ℝ) ≤ M / c.L := by positivity
  have h4 : M / c.L * (Real.log c.Gm - Real.log c.Gp) ≤ M * ((P : ℝ) / Q / c.L) := by
    calc M / c.L * (Real.log c.Gm - Real.log c.Gp) ≤ M / c.L * ((P : ℝ) / Q) :=
          mul_le_mul_of_nonneg_left h3 hML
      _ = M * ((P : ℝ) / Q / c.L) := by ring
  linarith

/-! ### The induction -/

/-- **Chebyshev-type bound from a certificate.**  If the base range `M ≤ M₀` is covered and the
margin `β log M₀ + γ ≤ (D g (1 − 1/x0) − P/(QL))·M₀` holds, then `log lcm(1..M) ≤ g·M` for all
`M`. -/
theorem log_lcm_le (h : c.Ok) (hx0 : 2 ≤ c.x0) (hD : 0 < c.D) (P Q : ℕ) (hQ : 0 < Q)
    (hG : c.Gm ^ Q * 10 ^ (10 * P) ≤ c.Gp ^ Q * 27182818283 ^ P)
    (g : ℝ) (hg : 0 ≤ g) (M₀ : ℕ) (hLM : c.L ≤ M₀)
    (hbase : ∀ M ≤ M₀, Real.log (lcmUpto M : ℝ) ≤ g * M)
    (hκ : (∑ i, ((c.ap i : ℝ) / 2 + c.am i)) / M₀
      ≤ c.D * g - c.D * g / c.x0 - (P : ℝ) / Q / c.L)
    (hmarg : (∑ i, ((c.ap i : ℝ) / 2 + c.am i)) * Real.log M₀ + ∑ i, (c.ap i : ℝ)
      ≤ (c.D * g - c.D * g / c.x0 - (P : ℝ) / Q / c.L) * M₀) :
    ∀ M, Real.log (lcmUpto M : ℝ) ≤ g * M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  rcases le_or_gt M M₀ with hsmall | hbig
  · exact hbase M hsmall
  have hM0pos : 0 < M₀ := by
    have := h.2.1; have := h.2.2.1; omega
  have hstep := c.log_lcm_step h P Q hQ hG M (hLM.trans hbig.le)
  have hlt : M / c.x0 < M := Nat.div_lt_self (by omega) (by omega)
  have hih := ih _ hlt
  set β := ∑ i, ((c.ap i : ℝ) / 2 + c.am i) with hβ
  set γ := ∑ i, (c.ap i : ℝ) with hγ
  set α := (P : ℝ) / Q / c.L with hα
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun i _ => by positivity
  have hx0R : (2 : ℝ) ≤ c.x0 := by exact_mod_cast hx0
  have hDR : (0 : ℝ) < c.D := by exact_mod_cast hD
  have hdiv : ((M / c.x0 : ℕ) : ℝ) ≤ (M : ℝ) / c.x0 := Nat.cast_div_le
  have hih' : (c.D : ℝ) * Real.log (lcmUpto (M / c.x0) : ℝ) ≤ c.D * g * ((M : ℝ) / c.x0) := by
    have := mul_le_mul_of_nonneg_left hih hDR.le
    have h2 := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hDR.le hg)
    nlinarith
  have hM0R : (0 : ℝ) < M₀ := by exact_mod_cast hM0pos
  have hMM : (M₀ : ℝ) ≤ M := by exact_mod_cast hbig.le
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hM0R hMM
  have hlogM : Real.log M ≤ Real.log M₀ + M / M₀ - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hMpos hM0R)
    rw [Real.log_div hMpos.ne' hM0R.ne'] at this
    linarith
  set κ := (c.D : ℝ) * g - c.D * g / c.x0 - α with hκdef
  have hκ0 : 0 ≤ κ - β / M₀ := by linarith
  have hlin : (κ - β / M₀) * M₀ ≤ (κ - β / M₀) * M := mul_le_mul_of_nonneg_left hMM hκ0
  have hβM : β / M₀ * M₀ = β := by field_simp
  have hβM' : β * (M / M₀) = β / M₀ * M := by ring
  have hlogβ := mul_le_mul_of_nonneg_left hlogM hβ0
  have hDgx : (c.D : ℝ) * g * ((M : ℝ) / c.x0) = c.D * g / c.x0 * M := by ring
  have key : (c.D : ℝ) * Real.log (lcmUpto M : ℝ) ≤ c.D * (g * M) := by
    nlinarith
  exact le_of_mul_le_mul_left key hDR

/-! ### The base range, by computation -/

theorem lcmUpto_succ (m : ℕ) : lcmUpto (m + 1) = Nat.lcm (lcmUpto m) (m + 1) := by
  unfold lcmUpto
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ m + 1), Finset.lcm_insert]
  simp only [id]
  rw [Nat.lcm_comm]
  rfl

/-- Running check: `log₂ lcm(1..j) < ⌊j·u/v⌋` (hence `lcm(1..j) < 2^⌊j·u/v⌋`) for
`j = m, …, m + f − 1`, carrying `lcm(1..m−1)`. -/
def baseGo (u v : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, acc, m =>
    let acc' := Nat.lcm acc m
    if acc'.log2 < m * u / v then baseGo u v f acc' (m + 1) else false

theorem baseGo_spec (u v : ℕ) : ∀ f m, baseGo u v f (lcmUpto m) (m + 1) = true →
    ∀ j, m < j → j ≤ m + f → lcmUpto j < 2 ^ (j * u / v) := by
  intro f
  induction f with
  | zero => intro m _ j h1 h2; omega
  | succ f ih =>
    intro m hgo j h1 h2
    simp only [baseGo] at hgo
    rw [← lcmUpto_succ] at hgo
    by_cases hc : (lcmUpto (m + 1)).log2 < (m + 1) * u / v
    · rw [if_pos hc] at hgo
      rcases Nat.lt_or_ge (m + 1) j with hj | hj
      · exact ih (m + 1) hgo j hj (by omega)
      · rw [show j = m + 1 by omega]
        exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) hc)
    · rw [if_neg hc] at hgo; exact absurd hgo (by simp)

/-- The base range from a successful run. -/
theorem base_of_go (u v M₀ : ℕ) (hgo : baseGo u v M₀ 1 1 = true) (g : ℝ)
    (hg : (u : ℝ) / v * Real.log 2 ≤ g) :
    ∀ M ≤ M₀, Real.log (lcmUpto M : ℝ) ≤ g * M := by
  intro M hM
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp [lcmUpto]
  have h0 : lcmUpto 0 = 1 := by simp [lcmUpto]
  have hlt := baseGo_spec u v M₀ 0 (by rw [h0]; exact hgo) M hMpos (by omega)
  have hpos : (0 : ℝ) < (lcmUpto M : ℝ) := by exact_mod_cast lcmUpto_pos _
  have hR : (lcmUpto M : ℝ) ≤ (2 : ℝ) ^ (M * u / v) := by exact_mod_cast hlt.le
  have hl := Real.log_le_log hpos hR
  rw [Real.log_pow] at hl
  have hfl : ((M * u / v : ℕ) : ℝ) ≤ (M : ℝ) * u / v := by
    have := Nat.cast_div_le (α := ℝ) (m := M * u) (n := v)
    push_cast at this; exact this
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hMR : (0 : ℝ) ≤ M := by positivity
  have e : (M : ℝ) * u / v * Real.log 2 = M * ((u : ℝ) / v * Real.log 2) := by ring
  calc Real.log (lcmUpto M : ℝ) ≤ ((M * u / v : ℕ) : ℝ) * Real.log 2 := hl
    _ ≤ (M : ℝ) * u / v * Real.log 2 := mul_le_mul_of_nonneg_right hfl hl2
    _ = M * ((u : ℝ) / v * Real.log 2) := e
    _ ≤ M * g := mul_le_mul_of_nonneg_left hg hMR
    _ = g * M := by ring

/-! ### Evaluating the constants -/

theorem sum_beta_eq (A B : ℕ) (hA : ∑ i, c.ap i = A) (hB : ∑ i, c.am i = B) :
    ∑ i, ((c.ap i : ℝ) / 2 + c.am i) = (A : ℝ) / 2 + B := by
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  have hA' : (∑ i, (c.ap i : ℝ)) = A := by exact_mod_cast hA
  have hB' : (∑ i, (c.am i : ℝ)) = B := by exact_mod_cast hB
  rw [hA', hB']

theorem sum_gamma_eq (A : ℕ) (hA : ∑ i, c.ap i = A) : ∑ i, (c.ap i : ℝ) = A := by
  exact_mod_cast hA

end Cert

end CollatzMoonshot.FrontA.ChebyshevCert
