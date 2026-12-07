/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernel
import CollatzMoonshot.FrontA.TwoLogPNT

/-!
# A seven-factor Rhin kernel below Rhin's exponent

Rhin 1987 / Wu 2003 use the six factors `x−3, x−2, x−4, 5x−12, 17x²−102x+144, 19x²−108x+144`
on `[2,3] ∪ [3,4]`; the best exponent in that family is `7.6153` (Wu 2003 §5 reports `7.6155`).
An LP column-generation search over all integer linear factors `ax − b` (`a ≤ 40`) and
quadratics `ax² + bx + c` (`a ≤ 40`, roots or real part in `[1.7, 4.3]`, sup-norm `≤ 40` on
`[2,4]`) in the same Wu framework (computed offline) finds that adding

      `Q₇ = 6x² − 35x + 48`     (roots 2.205, 3.629; `(12,x)`-content `(c₂, c₃) = (1, 1)`)

lowers the exponent to `7.4491` (continuous weights) and, with `13x² − 72x + 96` as an eighth
factor, to `7.4328`.  At the certificate-friendly weights used here,
`(693, 511, 454, 148, 33, 29, 35)/1000` on `(x−3, x−2, x−4, 5x−12, Q₅, Q₆, Q₇)`, the sharp rates
are `τ₁ = 1.52369`, `τ₂ = 1.52828`, `τ⁽⁰⁾ = 2.92108`, giving `7.4874` at the
prime-number-theorem denominator rate.  (The best scale-1000 weights give `7.4541`, but with
`τ₁ ≈ τ₂`; these weights open a gap `τ₂ − τ₁ = 0.0046`, i.e. a factor `e^9.2` per block, which the
Rhin-lite determinant-dominance route needs.)

Control: the same evaluator reproduces Rhin's `7.61593` and Rhin-lite's `7.6526`.  Exact check
(big-integer arithmetic, 3n-digit decimals): at `n = 500, 1000`,
`lcm(1..n)·∫ H/x^(n+1)` is an integer plus an integer multiple of `log(3/2)` (resp. `log(4/3)`),
with `(1/n) log|I| = −1.525`, `(1/n) log h_n = 2.911` at `n = 1000`, against `−1.512`, `2.878`
for the Rhin-lite weights (the known-answer control).

This file: the kernel, its degree and `(12,x)`-content (**proved**).
`TwoLogKernelSevenCert.lean` proves the remainder and central-coefficient leaves by exact
certificates; `TwoLogKernelSevenDet.lean` the non-degeneracy leaf `sevenKernel_det`;
`TwoLogKernelSevenMeasure.lean` assembles `EffectiveTwoLogMeasure 7.55` under Trudgian's explicit
PNT (`sevenKernel_effectiveMeasure`), below Rhin's `7.616`.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

/-- The new factor `Q₇ = 6x² − 35x + 48`. -/
noncomputable def kQ7 : ℤ[X] := C 6 * X ^ 2 - C 35 * X + C 48

def kw1 : ℕ := 693
def kw2 : ℕ := 511
def kw3 : ℕ := 454
def kw4 : ℕ := 148
def kw5 : ℕ := 33
def kw6 : ℕ := 29
def kw7 : ℕ := 35

/-- Degree balance: `Σ wᵢ deg Qᵢ = 2·1000`. -/
theorem kw_degree_balance : kw1 + kw2 + kw3 + kw4 + 2 * kw5 + 2 * kw6 + 2 * kw7 = 2000 := by
  norm_num [kw1, kw2, kw3, kw4, kw5, kw6, kw7]

/-- 2-adic balance (half-units): `w₂ + 2w₃ + 2w₄ + 3w₅ + 4w₆ + 2w₇ = 2·1000`. -/
theorem kw_v2_balance : kw2 + 2 * kw3 + 2 * kw4 + 3 * kw5 + 4 * kw6 + 2 * kw7 = 2000 := by
  norm_num [kw2, kw3, kw4, kw5, kw6, kw7]

/-- 3-adic balance: `w₁ + w₄ + 2w₅ + 2w₆ + w₇ = 1000`. -/
theorem kw_v3_balance : kw1 + kw4 + 2 * kw5 + 2 * kw6 + kw7 = 1000 := by
  norm_num [kw1, kw4, kw5, kw6, kw7]

/-- The index `N = 2000t` (all exponents even, so the integrands are nonnegative). -/
def sevenIndex (t : ℕ) : ℕ := 2000 * t

/-- The seven-factor kernel `H_t = ∏ Qᵢ^(2wᵢt)`. -/
noncomputable def sevenKernel (t : ℕ) : ℤ[X] :=
  rhinLiteQ1 ^ (2 * kw1 * t) * rhinLiteQ2 ^ (2 * kw2 * t) * rhinLiteQ3 ^ (2 * kw3 * t) *
    rhinLiteQ4 ^ (2 * kw4 * t) * rhinLiteQ5 ^ (2 * kw5 * t) * rhinLiteQ6 ^ (2 * kw6 * t) *
    kQ7 ^ (2 * kw7 * t)

theorem sevenKernel_natDegree (t : ℕ) : (sevenKernel t).natDegree = 2 * sevenIndex t := by
  rw [sevenKernel, sevenIndex, rhinLiteQ1, rhinLiteQ2, rhinLiteQ3, rhinLiteQ4, rhinLiteQ5,
    rhinLiteQ6, kQ7]
  compute_degree!
  all_goals simp only [kw1, kw2, kw3, kw4, kw5, kw6, kw7]
  all_goals omega

theorem sevenKernel_map_real_natDegree (t : ℕ) :
    ((sevenKernel t).map (Int.castRingHom ℝ)).natDegree = 2 * sevenIndex t := by
  rw [natDegree_map_eq_of_injective (by exact_mod_cast Int.cast_injective),
    sevenKernel_natDegree]

/-- **3-adic content** `3^(N−j) ∣ [x^j] H_t` (orders `(1,0,0,1,2,2,1)`, total `N`). -/
theorem sevenKernel_three_adic (t j : ℕ) :
    (3 : ℤ) ^ (sevenIndex t - j) ∣ (sevenKernel t).coeff j := by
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
  have hprod : Dvd3Adic
      (((((((2 * kw1 * t) * 1) + 0) + 0) + ((2 * kw4 * t) * 1)
        + ((2 * kw5 * t) * 2)) + ((2 * kw6 * t) * 2)) + ((2 * kw7 * t) * 1))
      (sevenKernel t) := by
    rw [sevenKernel]
    exact Dvd3Adic_mul (Dvd3Adic_mul (Dvd3Adic_mul (Dvd3Adic_mul (Dvd3Adic_mul (Dvd3Adic_mul
      (Dvd3Adic_pow hQ1 (2 * kw1 * t))
      (Dvd3Adic_zero (rhinLiteQ2 ^ (2 * kw2 * t))))
      (Dvd3Adic_zero (rhinLiteQ3 ^ (2 * kw3 * t))))
      (Dvd3Adic_pow hQ4 (2 * kw4 * t)))
      (Dvd3Adic_pow hQ5 (2 * kw5 * t)))
      (Dvd3Adic_pow hQ6 (2 * kw6 * t)))
      (Dvd3Adic_pow hQ7 (2 * kw7 * t))
  have heq : ((((((2 * kw1 * t) * 1) + 0) + 0) + ((2 * kw4 * t) * 1)
        + ((2 * kw5 * t) * 2)) + ((2 * kw6 * t) * 2)) + ((2 * kw7 * t) * 1) = sevenIndex t := by
    simp only [sevenIndex, kw1, kw4, kw5, kw6, kw7]; ring
  rw [← heq]
  exact hprod j

/-- **2-adic content** `4^(N−j) ∣ [x^j] H_t` (squares of `x−2` and `Q₅`, as in Rhin-lite;
`Q₇ ∈ (4,x)`). -/
theorem sevenKernel_two_adic (t j : ℕ) :
    (4 : ℤ) ^ (sevenIndex t - j) ∣ (sevenKernel t).coeff j := by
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
  have p1 : Dvd4Adic 0 (rhinLiteQ1 ^ (2 * kw1 * t)) := Dvd4Adic_zero _
  have p2 : Dvd4Adic (kw2 * t) (rhinLiteQ2 ^ (2 * kw2 * t)) := by
    have e2 : rhinLiteQ2 ^ (2 * kw2 * t) = (rhinLiteQ2 ^ 2) ^ (kw2 * t) := by
      rw [← pow_mul]; congr 1; ring
    rw [e2]; simpa using Dvd4Adic_pow hQ2sq (kw2 * t)
  have p3 : Dvd4Adic (2 * kw3 * t) (rhinLiteQ3 ^ (2 * kw3 * t)) := by
    simpa using Dvd4Adic_pow hQ3 (2 * kw3 * t)
  have p4 : Dvd4Adic (2 * kw4 * t) (rhinLiteQ4 ^ (2 * kw4 * t)) := by
    simpa using Dvd4Adic_pow hQ4 (2 * kw4 * t)
  have p5 : Dvd4Adic (3 * kw5 * t) (rhinLiteQ5 ^ (2 * kw5 * t)) := by
    have e5 : rhinLiteQ5 ^ (2 * kw5 * t) = (rhinLiteQ5 ^ 2) ^ (kw5 * t) := by
      rw [← pow_mul]; congr 1; ring
    rw [e5, show 3 * kw5 * t = kw5 * t * 3 by ring]
    exact Dvd4Adic_pow hQ5sq (kw5 * t)
  have p6 : Dvd4Adic (2 * kw6 * t * 2) (rhinLiteQ6 ^ (2 * kw6 * t)) :=
    Dvd4Adic_pow hQ6 (2 * kw6 * t)
  have p7 : Dvd4Adic (2 * kw7 * t) (kQ7 ^ (2 * kw7 * t)) := by
    simpa using Dvd4Adic_pow hQ7 (2 * kw7 * t)
  have hprod : Dvd4Adic
      ((((((0 + kw2 * t) + 2 * kw3 * t) + 2 * kw4 * t) + 3 * kw5 * t)
        + 2 * kw6 * t * 2) + 2 * kw7 * t)
      (sevenKernel t) := by
    rw [sevenKernel]
    exact Dvd4Adic_mul (Dvd4Adic_mul (Dvd4Adic_mul (Dvd4Adic_mul (Dvd4Adic_mul
      (Dvd4Adic_mul p1 p2) p3) p4) p5) p6) p7
  have heq : ((((((0 + kw2 * t) + 2 * kw3 * t) + 2 * kw4 * t) + 3 * kw5 * t)
        + 2 * kw6 * t * 2) + 2 * kw7 * t) = sevenIndex t := by
    simp only [sevenIndex, kw2, kw3, kw4, kw5, kw6, kw7]; ring
  rw [← heq]
  exact hprod j

/-- **`(12,x)^N`-content** of the seven-factor kernel (proved). -/
theorem sevenKernel_content (t j : ℕ) :
    (12 : ℤ) ^ (sevenIndex t - j) ∣ (sevenKernel t).coeff j := by
  set k := sevenIndex t - j
  have h4 := sevenKernel_two_adic t j
  have h3 := sevenKernel_three_adic t j
  have hcop : IsCoprime ((4 : ℤ) ^ k) ((3 : ℤ) ^ k) :=
    (show IsCoprime (4 : ℤ) 3 from ⟨1, -1, by ring⟩).pow
  have hmul := hcop.mul_dvd h4 h3
  rwa [← mul_pow, show (4 : ℤ) * 3 = 12 by norm_num] at hmul

end CollatzMoonshot.FrontA.TwoLog
