/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Chebyshev's elementary bound `ψ(x) ≲ 1.1056·x`, explicit, for the two-log measure

The Rhin-lite exponent is `μ(γ) = log(18γ)/log(40/(9γ))` for any explicit
`lcmUpto N ≤ C·γ^N`.  Mathlib's Chebyshev bound has `log γ → log 4 = 1.386` (exponent `≈ 41`).
Chebyshev's 1852 factorial ratio

```text
  R(n) = (30n)!·n! / ((15n)!·(10n)!·(6n)!)
```

gives `log γ → (6/5)·A/30 = 1.10555`, `A = 30 log 30 − 15 log 15 − 10 log 10 − 6 log 6
= 14 log 2 + 9 log 3 + 5 log 5 ≈ 27.6388`, hence an unconditional exponent `≈ 10.38`.

## Structure

* `cheb_floor` — `⌊x/2⌋+⌊x/3⌋+⌊x/5⌋ + [x ≥ 1] ≤ x + ⌊x/30⌋ + [x ≥ 6]` (`omega`).
* `cheb_dvd` — `lcm(1..30n)·(15n)!(10n)!(6n)! ∣ lcm(1..5n)·(30n)!·n!` (Legendre + `cheb_floor`).
* `log_chebRatio_le` — `log R(n) ≤ 27.639·n` for `n ≥ 1` (Stirling, both directions).
* `log_lcmUpto_thirty_le` — `log lcm(1..30n) ≤ 33.2·n + 330000` (strong induction, `n ↦ ⌈n/6⌉`).
* `lcmUpto_le_elementary` — `lcmUpto N ≤ e^330034 · (e^1.10667)^N` for every `N`.
-/

namespace CollatzMoonshot.FrontA.ChebyshevElem

open Nat Finset

/-! ### The combinatorial core -/

/-- **Chebyshev's floor inequality.**  `f(x) = x − ⌊x/2⌋ − ⌊x/3⌋ − ⌊x/5⌋ + ⌊x/30⌋` is `≥ 0`, and
`≥ 1` on `1 ≤ x ≤ 5`. -/
theorem cheb_floor (x : ℕ) :
    x / 2 + x / 3 + x / 5 + (if 1 ≤ x then 1 else 0) ≤ x + x / 30 + (if 6 ≤ x then 1 else 0) := by
  split_ifs <;> omega

/-- The floor inequality at `x = ⌊30n/m⌋`. -/
theorem cheb_term (n m : ℕ) (hm : 0 < m) :
    15 * n / m + 10 * n / m + 6 * n / m + (if m ≤ 30 * n then 1 else 0)
      ≤ 30 * n / m + n / m + (if m ≤ 5 * n then 1 else 0) := by
  have hdiv : ∀ k c : ℕ, 0 < k → (k * c) * n / (k * m) = c * n / m := by
    intro k c hk
    rw [show (k * c) * n = k * (c * n) by ring, Nat.mul_div_mul_left _ _ hk]
  set x := 30 * n / m with hx
  have h15 : 15 * n / m = x / 2 := by
    rw [hx, Nat.div_div_eq_div_mul, mul_comm m 2, ← hdiv 2 15 (by norm_num)]
  have h10 : 10 * n / m = x / 3 := by
    rw [hx, Nat.div_div_eq_div_mul, mul_comm m 3, ← hdiv 3 10 (by norm_num)]
  have h6 : 6 * n / m = x / 5 := by
    rw [hx, Nat.div_div_eq_div_mul, mul_comm m 5, ← hdiv 5 6 (by norm_num)]
  have h1 : n / m = x / 30 := by
    rw [hx, Nat.div_div_eq_div_mul, mul_comm m 30]
    exact (Nat.mul_div_mul_left n m (by norm_num : 0 < 30)).symm
  have hi1 : m ≤ 30 * n ↔ 1 ≤ x := by
    rw [hx, Nat.le_div_iff_mul_le hm, one_mul]
  have hi6 : m ≤ 5 * n ↔ 6 ≤ x := by
    rw [hx, Nat.le_div_iff_mul_le hm]; omega
  rw [h15, h10, h6, h1]
  have hc := cheb_floor x
  clear_value x
  split_ifs at hc ⊢ <;> omega

/-- `#{1 ≤ i < b : p^i ≤ M} = log_p M` when `log_p M < b`. -/
theorem sum_ite_pow_le (p M b : ℕ) (hp : 1 < p) (hb : Nat.log p M < b) :
    (∑ i ∈ Ico 1 b, if p ^ i ≤ M then 1 else 0) = Nat.log p M := by
  rw [Finset.sum_boole]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Nat.log_zero_right, Nat.cast_id]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    have := pow_pos (show 0 < p by omega) i
    omega
  have hfil : (Ico 1 b).filter (fun i => p ^ i ≤ M) = Ico 1 (Nat.log p M + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    rw [← Nat.le_log_iff_pow_le hp hM.ne']
    omega
  rw [hfil, Nat.card_Ico]; simp

/-- **Chebyshev's divisibility.**  `lcm(1..30n)·(15n)!(10n)!(6n)! ∣ lcm(1..5n)·(30n)!·n!`. -/
theorem cheb_dvd (n : ℕ) :
    lcmUpto (30 * n) * ((15 * n)! * (10 * n)! * (6 * n)!)
      ∣ lcmUpto (5 * n) * ((30 * n)! * n !) := by
  have hL : lcmUpto (30 * n) * ((15 * n)! * (10 * n)! * (6 * n)!) ≠ 0 := by
    have := lcmUpto_pos (30 * n); positivity
  have hR : lcmUpto (5 * n) * ((30 * n)! * n !) ≠ 0 := by
    have := lcmUpto_pos (5 * n); positivity
  rw [← Nat.factorization_prime_le_iff_dvd hL hR]
  intro p hp
  have hp1 := hp.one_lt
  set b := Nat.log p (30 * n) + 1 with hbdef
  have hlogb : ∀ k ≤ 30, Nat.log p (k * n) < b := by
    intro k hk
    have : Nat.log p (k * n) ≤ Nat.log p (30 * n) :=
      Nat.log_mono_right (Nat.mul_le_mul_right n hk)
    omega
  have hfac : ∀ k ≤ 30, ((k * n)!).factorization p = ∑ i ∈ Ico 1 b, k * n / p ^ i :=
    fun k hk => Nat.factorization_factorial hp (hlogb k hk)
  have hfac1 : (n !).factorization p = ∑ i ∈ Ico 1 b, n / p ^ i := by
    have := hfac 1 (by norm_num); simpa using this
  have hA : (15 * n)! * (10 * n)! * (6 * n)! ≠ 0 := by positivity
  have hA' : (15 * n)! * (10 * n)! ≠ 0 := by positivity
  have hB : (30 * n)! * n ! ≠ 0 := by positivity
  simp only [Nat.factorization_mul (lcmUpto_ne_zero (30 * n)) hA,
    Nat.factorization_mul (lcmUpto_ne_zero (5 * n)) hB,
    Nat.factorization_mul hA' (factorial_ne_zero (6 * n)),
    Nat.factorization_mul (factorial_ne_zero (15 * n)) (factorial_ne_zero (10 * n)),
    Nat.factorization_mul (factorial_ne_zero (30 * n)) (factorial_ne_zero n),
    Finsupp.coe_add, Pi.add_apply, factorization_lcmUpto _ hp,
    hfac 15 (by norm_num), hfac 10 (by norm_num), hfac 6 (by norm_num), hfac 30 le_rfl, hfac1]
  have hsum := Finset.sum_le_sum (s := Ico 1 b) (fun i _ => cheb_term n (p ^ i) (by positivity))
  simp only [Finset.sum_add_distrib] at hsum
  rw [sum_ite_pow_le p (30 * n) b hp1 (hlogb 30 le_rfl),
    sum_ite_pow_le p (5 * n) b hp1 (hlogb 5 (by norm_num))] at hsum
  omega

/-! ### Numerical logarithms -/

open Real in
/-- `log 3 < 1.0986123` (series of `log(2/3)` in `1/3`). -/
theorem log_three_lt : Real.log 3 < 1.0986123 := by
  have habs : |(1:ℝ)/3| = 1/3 := by rw [abs_of_pos]; norm_num
  have h := Real.abs_log_sub_add_sum_range_le (x := (1:ℝ)/3) (by rw [habs]; norm_num) 20
  rw [habs, show (1:ℝ) - 1/3 = 2/3 by norm_num,
    show Real.log ((2:ℝ)/3) = Real.log 2 - Real.log 3 by
      rw [Real.log_div (by norm_num) (by norm_num)], abs_le] at h
  have hsum : ∑ i ∈ Finset.range 20, ((1:ℝ)/3) ^ (i + 1) / (i + 1) < 0.4054651082 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hrem : ((1:ℝ)/3) ^ (20 + 1) / (1 - 1/3) ≤ 1 / 10 ^ 9 := by norm_num
  have h2 := Real.log_two_lt_d9
  linarith [h.1, h.2]

/-- `log 5 < 1.609438` (series of `log(4/5)` in `1/5`). -/
theorem log_five_lt : Real.log 5 < 1.609438 := by
  have habs : |(1:ℝ)/5| = 1/5 := by rw [abs_of_pos]; norm_num
  have h := Real.abs_log_sub_add_sum_range_le (x := (1:ℝ)/5) (by rw [habs]; norm_num) 12
  rw [habs, show (1:ℝ) - 1/5 = 4/5 by norm_num,
    show Real.log ((4:ℝ)/5) = 2 * Real.log 2 - Real.log 5 by
      rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2 ^ (2:ℕ) by norm_num,
        Real.log_pow]; push_cast; ring, abs_le] at h
  have hsum : ∑ i ∈ Finset.range 12, ((1:ℝ)/5) ^ (i + 1) / (i + 1) < 0.2231436 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hrem : ((1:ℝ)/5) ^ (12 + 1) / (1 - 1/5) ≤ 1 / 10 ^ 8 := by norm_num
  have h2 := Real.log_two_lt_d9
  linarith [h.1, h.2]

/-! ### Stirling in both directions -/

/-- Upper Stirling: `log k! ≤ k log k − k + ½ log k + 1` for `k ≥ 1` (`stirlingSeq k ≤ e/√2`). -/
theorem log_factorial_le (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k ! : ℝ) ≤ k * Real.log k - k + Real.log k / 2 + 1 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (k - 1))
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add,
    show k - 1 + 1 = k by omega, Stirling.stirlingSeq_one] at hanti
  have hspos : 0 < Stirling.stirlingSeq k := by
    have := Stirling.stirlingSeq'_pos (k - 1); rwa [show k - 1 + 1 = k by omega] at this
  have hlog := Real.log_le_log hspos hanti
  have hR : Real.log (Real.exp 1 / √2) = 1 - Real.log 2 / 2 := by
    rw [Real.log_div (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne',
      Real.log_exp, Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hF := Stirling.log_stirlingSeq_formula k
  have h2k : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log k :=
    Real.log_mul (by norm_num) hkpos.ne'
  have hke : Real.log ((k : ℝ) / Real.exp 1) = Real.log k - 1 := by
    rw [Real.log_div hkpos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [hR, hF, h2k, hke] at hlog
  linarith

/-- Lower Stirling (mathlib): `k log k − k + ½ log k + ½ log 2π ≤ log k!`. -/
theorem log_factorial_ge (k : ℕ) (hk : 1 ≤ k) :
    k * Real.log k - k + Real.log k / 2 + Real.log (2 * Real.pi) / 2 ≤ Real.log (k ! : ℝ) :=
  Stirling.le_log_factorial_stirling (by omega)

/-- **The Chebyshev ratio is at most `e^(27.639 n)`.**  For `n ≥ 1`,
`log (30n)! + log n! − log (15n)! − log (10n)! − log (6n)! ≤ 27.639·n`; the main term is
`n·(14 log 2 + 9 log 3 + 5 log 5) = 27.63876…·n` and the lower-order terms are negative. -/
theorem log_chebRatio_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((30 * n)! : ℝ) + Real.log (n ! : ℝ) - Real.log ((15 * n)! : ℝ)
      - Real.log ((10 * n)! : ℝ) - Real.log ((6 * n)! : ℝ) ≤ 27.639 * n := by
  have u30 := log_factorial_le (30 * n) (by omega)
  have u1 := log_factorial_le n hn
  have l15 := log_factorial_ge (15 * n) (by omega)
  have l10 := log_factorial_ge (10 * n) (by omega)
  have l6 := log_factorial_ge (6 * n) (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set ln := Real.log (n : ℝ) with hln
  have hln0 : 0 ≤ ln := Real.log_nonneg (by exact_mod_cast hn)
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  have l3 := log_three_lt
  have l5 := log_five_lt
  have l3' : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have l5' : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hmul : ∀ c : ℕ, (0 : ℝ) < c → Real.log (((c * n : ℕ)) : ℝ) = Real.log c + ln := by
    intro c hc
    rw [Nat.cast_mul, Real.log_mul hc.ne' hnpos.ne']
  have e30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have e15 : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have e10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have e6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hmul 30 (by norm_num)] at u30
  rw [hmul 15 (by norm_num)] at l15
  rw [hmul 10 (by norm_num)] at l10
  rw [hmul 6 (by norm_num)] at l6
  push_cast at u30 l15 l10 l6
  rw [e30] at u30
  rw [e15] at l15
  rw [e10] at l10
  rw [e6] at l6
  have h2pi : Real.log 6 ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
  rw [e6] at h2pi
  have m2 : (n : ℝ) * Real.log 2 ≤ n * 0.6931471808 := mul_le_mul_of_nonneg_left l2.le hnpos.le
  have m3 : (n : ℝ) * Real.log 3 ≤ n * 1.0986123 := mul_le_mul_of_nonneg_left l3.le hnpos.le
  have m5 : (n : ℝ) * Real.log 5 ≤ n * 1.609438 := mul_le_mul_of_nonneg_left l5.le hnpos.le
  linarith [m2, m3, m5, hln0, h2pi, l2', l3', l5']

/-! ### The recursion `n ↦ ⌈n/6⌉` -/

/-- One Chebyshev step: `log lcm(1..30n) ≤ log lcm(1..5n) + 27.639·n` for `n ≥ 1`. -/
theorem log_lcm_step (n : ℕ) (hn : 1 ≤ n) :
    Real.log (lcmUpto (30 * n) : ℝ) ≤ Real.log (lcmUpto (5 * n) : ℝ) + 27.639 * n := by
  have hd := Nat.le_of_dvd (by have := lcmUpto_pos (5 * n); positivity) (cheb_dvd n)
  have hdR : ((lcmUpto (30 * n) * ((15 * n)! * (10 * n)! * (6 * n)!) : ℕ) : ℝ)
      ≤ ((lcmUpto (5 * n) * ((30 * n)! * n !) : ℕ) : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < ((lcmUpto (30 * n) * ((15 * n)! * (10 * n)! * (6 * n)!) : ℕ) : ℝ) := by
    have := lcmUpto_pos (30 * n); positivity
  have hlog := Real.log_le_log hpos hdR
  have p30 : (0 : ℝ) < (lcmUpto (30 * n) : ℝ) := by exact_mod_cast lcmUpto_pos _
  have p5 : (0 : ℝ) < (lcmUpto (5 * n) : ℝ) := by exact_mod_cast lcmUpto_pos _
  have f : ∀ m : ℕ, (0 : ℝ) < (m ! : ℝ) := fun m => by exact_mod_cast factorial_pos m
  push_cast at hlog
  rw [Real.log_mul p30.ne' (by have := f (15 * n); have := f (10 * n); have := f (6 * n); positivity),
    Real.log_mul (by have := f (15 * n); have := f (10 * n); positivity) (f _).ne',
    Real.log_mul (f _).ne' (f _).ne',
    Real.log_mul p5.ne' (by have := f (30 * n); have := f n; positivity),
    Real.log_mul (f _).ne' (f _).ne'] at hlog
  have hr := log_chebRatio_le n hn
  linarith

/-- `log M ≤ 11` for `1 ≤ M ≤ 30000` (`e^11 > 2.718^11 > 59000`). -/
theorem log_le_eleven (M : ℕ) (hM : 1 ≤ M) (hM' : M ≤ 30000) : Real.log (M : ℝ) ≤ 11 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Real.log_le_iff_le_exp hMpos]
  have he := Real.exp_one_gt_d9
  have h11 : (2.7182818283 : ℝ) ^ 11 ≤ Real.exp 1 ^ 11 :=
    pow_le_pow_left₀ (by norm_num) he.le 11
  rw [Real.exp_one_pow] at h11
  have : (M : ℝ) ≤ 30000 := by exact_mod_cast hM'
  push_cast at h11
  have h3 : (30000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 11 := by norm_num
  linarith

/-- **Chebyshev's bound on the block indices.**  `log lcm(1..30n) ≤ 33.2·n + 330000` for all `n`.
Strong induction: for `n ≤ 1000` the crude `lcm(1..M) ≤ M! ≤ M^M` and `log M ≤ 11`; for
`n > 1000`, `log_lcm_step` and monotonicity `lcm(1..5n) ∣ lcm(1..30⌈n/6⌉)`, closing because
`27.639 + 33.2/6 ≤ 33.2 − 27.67/n`. -/
theorem log_lcmUpto_thirty_le (n : ℕ) :
    Real.log (lcmUpto (30 * n) : ℝ) ≤ 33.2 * n + 330000 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases le_or_gt n 1000 with hsmall | hbig
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lcmUpto]
    have hM : 1 ≤ 30 * n := by omega
    have h1 : (lcmUpto (30 * n) : ℝ) ≤ ((30 * n : ℕ) : ℝ) ^ (30 * n) := by
      have := Nat.le_of_dvd (factorial_pos _) (lcmUpto_dvd_factorial (30 * n))
      have h2 := Nat.factorial_le_pow (30 * n)
      exact_mod_cast this.trans h2
    have hpos : (0 : ℝ) < (lcmUpto (30 * n) : ℝ) := by exact_mod_cast lcmUpto_pos _
    have hlog := Real.log_le_log hpos h1
    rw [Real.log_pow] at hlog
    have h11 := log_le_eleven (30 * n) hM (by omega)
    have hMR : (((30 * n : ℕ) : ℕ) : ℝ) ≤ 30000 := by exact_mod_cast (by omega : 30 * n ≤ 30000)
    have hM0 : (0 : ℝ) ≤ ((30 * n : ℕ) : ℝ) := by positivity
    have : ((30 * n : ℕ) : ℝ) * Real.log ((30 * n : ℕ) : ℝ) ≤ ((30 * n : ℕ) : ℝ) * 11 :=
      mul_le_mul_of_nonneg_left h11 hM0
    have hn0 : (0 : ℝ) ≤ n := by positivity
    push_cast at hMR this hlog ⊢
    linarith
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

/-- **Unconditional explicit denominator bound, Chebyshev's constant.**
`lcmUpto N ≤ e^330034 · (e^(33.2/30))^N` for every `N`; `33.2/30 = 1.10667`. -/
theorem lcmUpto_le_elementary (N : ℕ) :
    (lcmUpto N : ℝ) ≤ Real.exp 330034 * Real.exp (33.2 / 30) ^ N := by
  set n := (N + 29) / 30 with hn
  have hN : N ≤ 30 * n := by omega
  have hN' : 30 * n ≤ N + 29 := by omega
  have hmono : (lcmUpto N : ℝ) ≤ (lcmUpto (30 * n) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto hN)
  have hpos : (0 : ℝ) < (lcmUpto N : ℝ) := by exact_mod_cast lcmUpto_pos _
  have hlog := (Real.log_le_log hpos hmono).trans (log_lcmUpto_thirty_le n)
  have hnR : 30 * (n : ℝ) ≤ N + 29 := by exact_mod_cast hN'
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  linarith

end CollatzMoonshot.FrontA.ChebyshevElem
