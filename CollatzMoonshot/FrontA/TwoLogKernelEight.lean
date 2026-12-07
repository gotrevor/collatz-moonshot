/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelSevenCert
import CollatzMoonshot.FrontA.TwoLogDusart
import CollatzMoonshot.FrontA.TwoLogTwentyMeasure

/-!
# Every-index eight-factor kernel

Five weights are rounded down independently; the remaining three are solved
from degree and 2-adic and 3-adic balance. Thus the kernel exists at index `2n` for
every natural `n`, without restricting `n` to a multiple of 300 or 1000.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real Polynomial

/-- The eighth factor from the column-generation search. -/
noncomputable def kQ8 : ℤ[X] := C 13 * X ^ 2 - C 72 * X + C 96

def e8w4 (n : ℕ) : ℕ := 1435 * n / 10000
def e8w5 (n : ℕ) : ℕ := 309 * n / 10000
def e8w6 (n : ℕ) : ℕ := 320 * n / 10000
def e8w7 (n : ℕ) : ℕ := 292 * n / 10000
def e8w8 (n : ℕ) : ℕ := 31 * n / 10000
def e8w1 (n : ℕ) : ℕ := n - (e8w4 n + 2 * e8w5 n + 2 * e8w6 n + e8w7 n + e8w8 n)
def e8w2 (n : ℕ) : ℕ := 2 * e8w4 n + 3 * e8w5 n + 4 * e8w6 n + 2 * e8w8 n
def e8w3 (n : ℕ) : ℕ := n - (2 * e8w4 n + 3 * e8w5 n + 4 * e8w6 n + e8w7 n + 3 * e8w8 n)

/-- The subtractions defining the dependent weights do not truncate. -/
theorem e8weight_feasible (n : ℕ) :
    e8w4 n + 2 * e8w5 n + 2 * e8w6 n + e8w7 n + e8w8 n ≤ n ∧
    2 * e8w4 n + 3 * e8w5 n + 4 * e8w6 n + e8w7 n + 3 * e8w8 n ≤ n := by
  simp only [e8w4, e8w5, e8w6, e8w7, e8w8]
  omega

/-- Exact degree and valuation balances at every index, including small `n`. -/
theorem e8weight_balance (n : ℕ) :
    e8w1 n + e8w2 n + e8w3 n + e8w4 n +
      2 * e8w5 n + 2 * e8w6 n + 2 * e8w7 n + 2 * e8w8 n = 2 * n ∧
    e8w2 n + 2 * e8w3 n + 2 * e8w4 n + 3 * e8w5 n +
      4 * e8w6 n + 2 * e8w7 n + 4 * e8w8 n = 2 * n ∧
    e8w1 n + e8w4 n + 2 * e8w5 n + 2 * e8w6 n + e8w7 n + e8w8 n = n := by
  have := e8weight_feasible n
  simp only [e8w1, e8w2, e8w3]
  omega

/-- Eight factors, with even exponents to ensure pointwise nonnegativity. -/
noncomputable def eightKernel (n : ℕ) : ℤ[X] :=
  rhinLiteQ1 ^ (2 * e8w1 n) * rhinLiteQ2 ^ (2 * e8w2 n) *
    rhinLiteQ3 ^ (2 * e8w3 n) * rhinLiteQ4 ^ (2 * e8w4 n) *
    rhinLiteQ5 ^ (2 * e8w5 n) * rhinLiteQ6 ^ (2 * e8w6 n) *
    kQ7 ^ (2 * e8w7 n) * kQ8 ^ (2 * e8w8 n)

set_option maxHeartbeats 1000000 in
/-- The degree is exactly twice the index `2n`, at every `n`. -/
theorem eightKernel_natDegree (n : ℕ) : (eightKernel n).natDegree = 2 * (2 * n) := by
  rw [eightKernel, rhinLiteQ1, rhinLiteQ2, rhinLiteQ3, rhinLiteQ4,
    rhinLiteQ5, rhinLiteQ6, kQ7, kQ8]
  compute_degree!
  all_goals have := (e8weight_balance n).1
  all_goals omega

/-- The eighth factor has the `(4,x)`- and `(3,x)`-content used in the balances. -/
theorem kQ8_content : Dvd4Adic 2 kQ8 ∧ Dvd3Adic 1 kQ8 := by
  constructor
  · intro i
    match i with
    | 0 => norm_num [kQ8]
    | 1 => norm_num [kQ8]
    | k + 2 => rw [show 2 - (k + 2) = 0 by omega, pow_zero]; exact one_dvd _
  · intro i
    match i with
    | 0 => norm_num [kQ8]
    | k + 1 => rw [show 1 - (k + 1) = 0 by omega, pow_zero]; exact one_dvd _


/-- 3-adic coefficient content at every index `2n`. -/
theorem eightKernel_three_adic (n j : ℕ) :
    (3 : ℤ) ^ (2 * n - j) ∣ (eightKernel n).coeff j := by
  have hQ1 : Dvd3Adic 1 rhinLiteQ1 := by
    intro i
    match i with
    | 0 => have hc : rhinLiteQ1.coeff 0 = -3 := by simp [rhinLiteQ1]
           rw [hc]; norm_num
    | (k + 1) => have h0 : 1 - (k + 1) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _
  have hQ4 : Dvd3Adic 1 rhinLiteQ4 := by
    intro i
    match i with
    | 0 => have hc : rhinLiteQ4.coeff 0 = -12 := by simp [rhinLiteQ4]
           rw [hc]; norm_num
    | (k + 1) => have h0 : 1 - (k + 1) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _
  have hQ5 : Dvd3Adic 2 rhinLiteQ5 := by
    intro i
    match i with
    | 0 => have hc : rhinLiteQ5.coeff 0 = 144 := by simp [rhinLiteQ5]
           rw [hc]; norm_num
    | 1 => have hc : rhinLiteQ5.coeff 1 = -102 := by simp [rhinLiteQ5]
           rw [hc]; norm_num
    | (k + 2) => have h0 : 2 - (k + 2) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _
  have hQ6 : Dvd3Adic 2 rhinLiteQ6 := by
    intro i
    match i with
    | 0 => have hc : rhinLiteQ6.coeff 0 = 144 := by simp [rhinLiteQ6]
           rw [hc]; norm_num
    | 1 => have hc : rhinLiteQ6.coeff 1 = -108 := by simp [rhinLiteQ6]
           rw [hc]; norm_num
    | (k + 2) => have h0 : 2 - (k + 2) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _
  have hQ7 : Dvd3Adic 1 kQ7 := by
    intro i
    match i with
    | 0 => have hc : kQ7.coeff 0 = 48 := by simp [kQ7]
           rw [hc]; norm_num
    | (k + 1) => have h0 : 1 - (k + 1) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _

  have hp : Dvd3Adic
      (((((((2 * e8w1 n) * 1 + 0) + 0) + (2 * e8w4 n) * 1) +
        (2 * e8w5 n) * 2) + (2 * e8w6 n) * 2) + (2 * e8w7 n) * 1 +
        (2 * e8w8 n) * 1) (eightKernel n) := by
    rw [eightKernel]
    exact Dvd3Adic_mul (Dvd3Adic_mul (Dvd3Adic_mul (Dvd3Adic_mul (Dvd3Adic_mul
      (Dvd3Adic_mul (Dvd3Adic_mul
      (Dvd3Adic_pow hQ1 (2 * e8w1 n)) (Dvd3Adic_zero _)) (Dvd3Adic_zero _))
      (Dvd3Adic_pow hQ4 (2 * e8w4 n))) (Dvd3Adic_pow hQ5 (2 * e8w5 n)))
      (Dvd3Adic_pow hQ6 (2 * e8w6 n))) (Dvd3Adic_pow hQ7 (2 * e8w7 n)))
      (Dvd3Adic_pow kQ8_content.2 (2 * e8w8 n))
  have heq : (((((((2 * e8w1 n) * 1 + 0) + 0) + (2 * e8w4 n) * 1) +
        (2 * e8w5 n) * 2) + (2 * e8w6 n) * 2) + (2 * e8w7 n) * 1 +
        (2 * e8w8 n) * 1) = 2 * n := by
    have := (e8weight_balance n).2.2
    omega
  rw [← heq]
  exact hp j

/-- 2-adic coefficient content at every index `2n`. -/
theorem eightKernel_two_adic (n j : ℕ) :
    (4 : ℤ) ^ (2 * n - j) ∣ (eightKernel n).coeff j := by
  have hQ2sq : Dvd4Adic 1 (rhinLiteQ2 ^ 2) := by
    have hsq : rhinLiteQ2 ^ 2 = X ^ 2 - C 4 * X + C 4 := by simp [rhinLiteQ2]; ring
    intro i
    match i with
    | 0 => have hc : (rhinLiteQ2 ^ 2).coeff 0 = 4 := by rw [hsq]; simp
           rw [hc]; norm_num
    | (k + 1) => have h0 : 1 - (k + 1) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _
  have hQ3 : Dvd4Adic 1 rhinLiteQ3 := by
    intro i
    match i with
    | 0 => have hc : rhinLiteQ3.coeff 0 = -4 := by simp [rhinLiteQ3]
           rw [hc]; norm_num
    | (k + 1) => have h0 : 1 - (k + 1) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _
  have hQ4 : Dvd4Adic 1 rhinLiteQ4 := by
    intro i
    match i with
    | 0 => have hc : rhinLiteQ4.coeff 0 = -12 := by simp [rhinLiteQ4]
           rw [hc]; norm_num
    | (k + 1) => have h0 : 1 - (k + 1) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _
  have hQ6 : Dvd4Adic 2 rhinLiteQ6 := by
    intro i
    match i with
    | 0 => have hc : rhinLiteQ6.coeff 0 = 144 := by simp [rhinLiteQ6]
           rw [hc]; norm_num
    | 1 => have hc : rhinLiteQ6.coeff 1 = -108 := by simp [rhinLiteQ6]
           rw [hc]; norm_num
    | (k + 2) => have h0 : 2 - (k + 2) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _
  have hQ5sq : Dvd4Adic 3 (rhinLiteQ5 ^ 2) := by
    have hsq : rhinLiteQ5 ^ 2
        = C 289 * X ^ 4 - C 3468 * X ^ 3 + C 15300 * X ^ 2 - C 29376 * X + C 20736 := by
      simp [rhinLiteQ5]; ring
    intro i
    match i with
    | 0 => have hc : (rhinLiteQ5 ^ 2).coeff 0 = 20736 := by rw [hsq]; simp
           rw [hc]; norm_num
    | 1 => have hc : (rhinLiteQ5 ^ 2).coeff 1 = -29376 := by rw [hsq]; simp
           rw [hc]; norm_num
    | 2 => have hc : (rhinLiteQ5 ^ 2).coeff 2 = 15300 := by rw [hsq]; simp [Polynomial.coeff_X]
           rw [hc]; norm_num
    | (k + 3) => have h0 : 3 - (k + 3) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _
  have hQ7 : Dvd4Adic 1 kQ7 := by
    intro i
    match i with
    | 0 => have hc : kQ7.coeff 0 = 48 := by simp [kQ7]
           rw [hc]; norm_num
    | (k + 1) => have h0 : 1 - (k + 1) = 0 := by omega
                 rw [h0, pow_zero]; exact one_dvd _
  have p1 : Dvd4Adic 0 (rhinLiteQ1 ^ (2 * e8w1 n)) := Dvd4Adic_zero _
  have p2 : Dvd4Adic (e8w2 n) (rhinLiteQ2 ^ (2 * e8w2 n)) := by
    have e2 : rhinLiteQ2 ^ (2 * e8w2 n) = (rhinLiteQ2 ^ 2) ^ (e8w2 n) := by
      rw [pow_mul]
    rw [e2]; simpa using Dvd4Adic_pow hQ2sq (e8w2 n)
  have p3 : Dvd4Adic (2 * e8w3 n) (rhinLiteQ3 ^ (2 * e8w3 n)) := by
    simpa using Dvd4Adic_pow hQ3 (2 * e8w3 n)
  have p4 : Dvd4Adic (2 * e8w4 n) (rhinLiteQ4 ^ (2 * e8w4 n)) := by
    simpa using Dvd4Adic_pow hQ4 (2 * e8w4 n)
  have p5 : Dvd4Adic (3 * e8w5 n) (rhinLiteQ5 ^ (2 * e8w5 n)) := by
    have e5 : rhinLiteQ5 ^ (2 * e8w5 n) = (rhinLiteQ5 ^ 2) ^ (e8w5 n) := by
      rw [pow_mul]
    rw [e5, show 3 * e8w5 n = e8w5 n * 3 by ring]
    exact Dvd4Adic_pow hQ5sq (e8w5 n)
  have p6 : Dvd4Adic (2 * e8w6 n * 2) (rhinLiteQ6 ^ (2 * e8w6 n)) :=
    Dvd4Adic_pow hQ6 (2 * e8w6 n)
  have p7 : Dvd4Adic (2 * e8w7 n) (kQ7 ^ (2 * e8w7 n)) := by
    simpa using Dvd4Adic_pow hQ7 (2 * e8w7 n)

  have p8 : Dvd4Adic (2 * e8w8 n * 2) (kQ8 ^ (2 * e8w8 n)) :=
    Dvd4Adic_pow kQ8_content.1 (2 * e8w8 n)
  have hp : Dvd4Adic
      (((((((0 + e8w2 n) + 2 * e8w3 n) + 2 * e8w4 n) + 3 * e8w5 n) +
        2 * e8w6 n * 2) + 2 * e8w7 n) + 2 * e8w8 n * 2) (eightKernel n) := by
    rw [eightKernel]
    exact Dvd4Adic_mul (Dvd4Adic_mul (Dvd4Adic_mul (Dvd4Adic_mul (Dvd4Adic_mul
      (Dvd4Adic_mul (Dvd4Adic_mul p1 p2) p3) p4) p5) p6) p7) p8
  have heq : (((((((0 + e8w2 n) + 2 * e8w3 n) + 2 * e8w4 n) + 3 * e8w5 n) +
        2 * e8w6 n * 2) + 2 * e8w7 n) + 2 * e8w8 n * 2) = 2 * n := by
    have := (e8weight_balance n).2.1
    omega
  rw [← heq]
  exact hp j

/-- **Every-index denominator content.** The only remaining denominator of the
integral forms is `lcm(1..2n)`; no block restriction on `n` is present. -/
theorem eightKernel_content (n j : ℕ) :
    (12 : ℤ) ^ (2 * n - j) ∣ (eightKernel n).coeff j := by
  have hc : IsCoprime ((4 : ℤ) ^ (2 * n - j)) ((3 : ℤ) ^ (2 * n - j)) :=
    (show IsCoprime (4 : ℤ) 3 from ⟨1, -1, by ring⟩).pow
  have h := hc.mul_dvd (eightKernel_two_adic n j) (eightKernel_three_adic n j)
  rwa [← mul_pow, show (4 : ℤ) * 3 = 12 by norm_num] at h

theorem eightKernel_altNonneg (n : ℕ) : AltNonneg (eightKernel n) := by
  have s1 : AltNonneg (rhinLiteQ1 ^ 2) :=
    altNonneg_of_deg2 1 (-6) 9 (by simp [rhinLiteQ1]; ring) (by norm_num) (by norm_num) (by norm_num)
  have s2 : AltNonneg (rhinLiteQ2 ^ 2) :=
    altNonneg_of_deg2 1 (-4) 4 (by simp [rhinLiteQ2]; ring) (by norm_num) (by norm_num) (by norm_num)
  have s3 : AltNonneg (rhinLiteQ3 ^ 2) :=
    altNonneg_of_deg2 1 (-8) 16 (by simp [rhinLiteQ3]; ring) (by norm_num) (by norm_num)
      (by norm_num)
  have s4 : AltNonneg (rhinLiteQ4 ^ 2) :=
    altNonneg_of_deg2 25 (-120) 144 (by simp [rhinLiteQ4]; ring) (by norm_num) (by norm_num)
      (by norm_num)
  have s5 : AltNonneg rhinLiteQ5 :=
    altNonneg_of_deg2 17 (-102) 144 (by simp [rhinLiteQ5]; ring) (by norm_num) (by norm_num) (by norm_num)
  have s6 : AltNonneg rhinLiteQ6 :=
    altNonneg_of_deg2 19 (-108) 144 (by simp [rhinLiteQ6]; ring) (by norm_num) (by norm_num) (by norm_num)
  have s7 : AltNonneg kQ7 :=
    altNonneg_of_deg2 6 (-35) 48 (by simp [kQ7]; ring) (by norm_num) (by norm_num) (by norm_num)
  have s8 : AltNonneg kQ8 :=
    altNonneg_of_deg2 13 (-72) 96 (by simp [kQ8]; ring) (by norm_num) (by norm_num) (by norm_num)
  have e : ∀ (Q : ℤ[X]) (w : ℕ), Q ^ (2 * w) = (Q ^ 2) ^ w := fun Q w => by
    rw [pow_mul]
  rw [eightKernel, e rhinLiteQ1, e rhinLiteQ2, e rhinLiteQ3, e rhinLiteQ4, e rhinLiteQ5,
    e rhinLiteQ6, e kQ7, e kQ8]
  apply AltNonneg.mul
  · exact (((((((s1.pow _).mul (s2.pow _)).mul (s3.pow _)).mul (s4.pow _)).mul
      ((s5.pow 2).pow _)).mul ((s6.pow 2).pow _)).mul ((s7.pow 2).pow _))
  · exact (s8.pow 2).pow _


/-- Nonnegative integrands come from even exponents, for every index. -/
theorem eightKernel_eval_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ ((eightKernel n).map (Int.castRingHom ℝ)).eval x := by
  have h : ∀ (y : ℝ) (k : ℕ), 0 ≤ y ^ (2 * k) := fun y k => by
    rw [pow_mul]; positivity
  simp only [eightKernel, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.eval_mul, Polynomial.eval_pow]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (h _ _) (h _ _)) (h _ _)) (h _ _)) (h _ _)) (h _ _)) (h _ _)) (h _ _)

/-- The integral forms are already available at every index `2n`. -/
theorem eightKernel_forms (n : ℕ) :
    ∃ A₁ A₂ : ℤ,
      (Nat.lcmUpto (2 * n) : ℝ) * kInt eightKernel (fun n => 2 * n) 2 3 n =
        (A₁ : ℝ) + ((Nat.lcmUpto (2 * n) * (eightKernel n).coeff (2 * n) : ℤ) : ℝ) * Real.log (3 / 2) ∧
      (Nat.lcmUpto (2 * n) : ℝ) * kInt eightKernel (fun n => 2 * n) 3 4 n =
        (A₂ : ℝ) + ((Nat.lcmUpto (2 * n) * (eightKernel n).coeff (2 * n) : ℤ) : ℝ) * Real.log (4 / 3) := by
  have hd : ∀ n, ((eightKernel n).map (Int.castRingHom ℝ)).natDegree = 2 * (2 * n) := by
    intro n
    rw [natDegree_map_eq_of_injective (by exact_mod_cast Int.cast_injective), eightKernel_natDegree]
  exact kernel_forms eightKernel (fun n => 2 * n)
    (fun n => (hd n).le) (fun n => by rw [hd]; omega) eightKernel_content n

/-- **Every-height target under the literature rate:** exponent `7.5` at every Rhin height,
given `PsiRateE14`.  Proved as `everyIndexEightTarget` (`TwoLogEightSevenFive`). -/
def EveryIndexEightTarget : Prop := PsiRateE14 → RhinHeightLog23Measure 7.5

end CollatzMoonshot.FrontA.TwoLog
