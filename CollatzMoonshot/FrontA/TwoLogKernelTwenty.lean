/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelSevenDet
import CollatzMoonshot.FrontA.TwoLogUniform

/-!
# A Rhin kernel at weight denominator `20` (small explicit constant)

The constant of `kernel_measure` is about `e^(−3·s·(K + τ⁰))` for block length `s`; the
seven-factor kernel has `s = 2000` and a useless constant.  At weight denominator `20` the only
balanced weight vector with exponent below `9` (exhaustive search over all balanced vectors) is

      `(14, 11, 9, 2, 1, 1)/20` on `(x−3, x−2, x−4, 5x−12, Q₅, Q₆)`  (no `Q₇`),

with sharp rates `τ₁ = 1.49028`, `τ₂ = 1.52579`, `τ⁽⁰⁾ = 2.88816` per unit index, exponent
`8.699` at the Rosser–Schoenfeld rate.  Index `N = 40t`, `H_t = ∏ Qᵢ^(2wᵢt)`.

**Non-degeneracy needs a new base case.**  The ratio-gap route of `TwoLogKernelSevenDet` (log-convexity from
`2κ·J₁(0) ≤ J₁(1)`) fails here: numerically `log(J₁(1)/(2κ·J₁(0))) = −1.10`, because at `t = 1`
the `[2,3]` integrand is spread over the whole interval.  Instead:
* `t = 0` directly: `2·log(3/2)·J₂(1) ≤ J₁(1)·log(4/3)` (margin `×2.5`, uniform upper sum on
  `[3,4]`, uniform lower sum on `[2,3]`);
* `t ≥ 1` by log-convexity from the base `2κ·J₁(1) ≤ J₁(2)` (margin `×1.17`; uniform upper sum
  for `J₁(1)`, lower sum for `J₁(2)`), `κ = 0.2175^40`.
Certificates: computed offline in exact rational arithmetic, same definitions.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial Set

def tw1 : ℕ := 14
def tw2 : ℕ := 11
def tw3 : ℕ := 9
def tw4 : ℕ := 2
def tw5 : ℕ := 1
def tw6 : ℕ := 1

/-- The index `N = 40t`. -/
def twentyIndex (t : ℕ) : ℕ := 40 * t

/-- The weight-`20` kernel `H_t = ∏ Qᵢ^(2wᵢt)`. -/
noncomputable def twentyKernel (t : ℕ) : ℤ[X] :=
  rhinLiteQ1 ^ (2 * tw1 * t) * rhinLiteQ2 ^ (2 * tw2 * t) * rhinLiteQ3 ^ (2 * tw3 * t) *
    rhinLiteQ4 ^ (2 * tw4 * t) * rhinLiteQ5 ^ (2 * tw5 * t) * rhinLiteQ6 ^ (2 * tw6 * t)

theorem twentyKernel_natDegree (t : ℕ) : (twentyKernel t).natDegree = 2 * twentyIndex t := by
  rw [twentyKernel, twentyIndex, rhinLiteQ1, rhinLiteQ2, rhinLiteQ3, rhinLiteQ4, rhinLiteQ5,
    rhinLiteQ6]
  compute_degree!
  all_goals simp only [tw1, tw2, tw3, tw4, tw5, tw6]
  all_goals omega

theorem twentyKernel_map_real_natDegree (t : ℕ) :
    ((twentyKernel t).map (Int.castRingHom ℝ)).natDegree = 2 * twentyIndex t := by
  rw [natDegree_map_eq_of_injective (by exact_mod_cast Int.cast_injective),
    twentyKernel_natDegree]

/-- **3-adic content** `3^(N−j) ∣ [x^j] H_t`. -/
theorem twentyKernel_three_adic (t j : ℕ) :
    (3 : ℤ) ^ (twentyIndex t - j) ∣ (twentyKernel t).coeff j := by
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
  have hprod : Dvd3Adic
      ((((((2 * tw1 * t) * 1) + 0) + 0) + ((2 * tw4 * t) * 1)
        + ((2 * tw5 * t) * 2)) + ((2 * tw6 * t) * 2))
      (twentyKernel t) := by
    rw [twentyKernel]
    exact Dvd3Adic_mul (Dvd3Adic_mul (Dvd3Adic_mul (Dvd3Adic_mul (Dvd3Adic_mul
      (Dvd3Adic_pow hQ1 (2 * tw1 * t))
      (Dvd3Adic_zero (rhinLiteQ2 ^ (2 * tw2 * t))))
      (Dvd3Adic_zero (rhinLiteQ3 ^ (2 * tw3 * t))))
      (Dvd3Adic_pow hQ4 (2 * tw4 * t)))
      (Dvd3Adic_pow hQ5 (2 * tw5 * t)))
      (Dvd3Adic_pow hQ6 (2 * tw6 * t))
  have heq : (((((2 * tw1 * t) * 1) + 0) + 0) + ((2 * tw4 * t) * 1)
        + ((2 * tw5 * t) * 2)) + ((2 * tw6 * t) * 2) = twentyIndex t := by
    simp only [twentyIndex, tw1, tw4, tw5, tw6]; ring
  rw [← heq]
  exact hprod j

/-- **2-adic content** `4^(N−j) ∣ [x^j] H_t`. -/
theorem twentyKernel_two_adic (t j : ℕ) :
    (4 : ℤ) ^ (twentyIndex t - j) ∣ (twentyKernel t).coeff j := by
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
  have p1 : Dvd4Adic 0 (rhinLiteQ1 ^ (2 * tw1 * t)) := Dvd4Adic_zero _
  have p2 : Dvd4Adic (tw2 * t) (rhinLiteQ2 ^ (2 * tw2 * t)) := by
    have e2 : rhinLiteQ2 ^ (2 * tw2 * t) = (rhinLiteQ2 ^ 2) ^ (tw2 * t) := by
      rw [← pow_mul]; congr 1; ring
    rw [e2]; simpa using Dvd4Adic_pow hQ2sq (tw2 * t)
  have p3 : Dvd4Adic (2 * tw3 * t) (rhinLiteQ3 ^ (2 * tw3 * t)) := by
    simpa using Dvd4Adic_pow hQ3 (2 * tw3 * t)
  have p4 : Dvd4Adic (2 * tw4 * t) (rhinLiteQ4 ^ (2 * tw4 * t)) := by
    simpa using Dvd4Adic_pow hQ4 (2 * tw4 * t)
  have p5 : Dvd4Adic (3 * tw5 * t) (rhinLiteQ5 ^ (2 * tw5 * t)) := by
    have e5 : rhinLiteQ5 ^ (2 * tw5 * t) = (rhinLiteQ5 ^ 2) ^ (tw5 * t) := by
      rw [← pow_mul]; congr 1; ring
    rw [e5, show 3 * tw5 * t = tw5 * t * 3 by ring]
    exact Dvd4Adic_pow hQ5sq (tw5 * t)
  have p6 : Dvd4Adic (2 * tw6 * t * 2) (rhinLiteQ6 ^ (2 * tw6 * t)) :=
    Dvd4Adic_pow hQ6 (2 * tw6 * t)
  have hprod : Dvd4Adic
      (((((0 + tw2 * t) + 2 * tw3 * t) + 2 * tw4 * t) + 3 * tw5 * t) + 2 * tw6 * t * 2)
      (twentyKernel t) := by
    rw [twentyKernel]
    exact Dvd4Adic_mul (Dvd4Adic_mul (Dvd4Adic_mul (Dvd4Adic_mul
      (Dvd4Adic_mul p1 p2) p3) p4) p5) p6
  have heq : ((((0 + tw2 * t) + 2 * tw3 * t) + 2 * tw4 * t) + 3 * tw5 * t) + 2 * tw6 * t * 2
      = twentyIndex t := by
    simp only [twentyIndex, tw2, tw3, tw4, tw5, tw6]; ring
  rw [← heq]
  exact hprod j

/-- **`(12,x)^N`-content** (proved). -/
theorem twentyKernel_content (t j : ℕ) :
    (12 : ℤ) ^ (twentyIndex t - j) ∣ (twentyKernel t).coeff j := by
  set k := twentyIndex t - j
  have h4 := twentyKernel_two_adic t j
  have h3 := twentyKernel_three_adic t j
  have hcop : IsCoprime ((4 : ℤ) ^ k) ((3 : ℤ) ^ k) :=
    (show IsCoprime (4 : ℤ) 3 from ⟨1, -1, by ring⟩).pow
  have hmul := hcop.mul_dvd h4 h3
  rwa [← mul_pow, show (4 : ℤ) * 3 = 12 by norm_num] at hmul

/-! ### The factor list and the pointwise envelope -/

/-- The six factors with their weights. -/
def fs20 : List QFac :=
  [⟨-3, 1, 0, tw1⟩, ⟨-2, 1, 0, tw2⟩, ⟨-4, 1, 0, tw3⟩, ⟨-12, 5, 0, tw4⟩,
    ⟨144, -102, 17, tw5⟩, ⟨144, -108, 19, tw6⟩]

/-- `|H_t(x)| = (∏|Qᵢ(x)|^wᵢ)^(2t)`. -/
theorem abs_twentyKernel_eval (t : ℕ) (x : ℝ) :
    |((twentyKernel t).map (Int.castRingHom ℝ)).eval x| = (prodR fs20 x) ^ (2 * t) := by
  simp only [twentyKernel, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
    Polynomial.eval_pow, eval_Q1, eval_Q2, eval_Q3, eval_Q4, eval_Q5, eval_Q6,
    prodR, fs20, QFac.evalR, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, abs_mul, abs_pow, mul_one, mul_pow, ← pow_mul]
  push_cast
  ring_nf

theorem twentyKernel_eval_nonneg (t : ℕ) (x : ℝ) :
    0 ≤ ((twentyKernel t).map (Int.castRingHom ℝ)).eval x := by
  have h : ∀ (y : ℝ) (k : ℕ), 0 ≤ y ^ (2 * k * t) := fun y k => by
    rw [show 2 * k * t = 2 * (k * t) by ring, pow_mul]; positivity
  simp only [twentyKernel, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
    Polynomial.eval_pow]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (h _ _) (h _ _)) (h _ _)) (h _ _)) (h _ _)) (h _ _)

theorem twentyKernel_integrand_eq (t : ℕ) {x : ℝ} (hx : 0 < x) :
    ((twentyKernel t).map (Int.castRingHom ℝ)).eval x / x ^ (twentyIndex t + 1)
      = gK fs20 20 x ^ (2 * t) / x := by
  have habs := abs_twentyKernel_eval t x
  rw [abs_of_nonneg (twentyKernel_eval_nonneg t x)] at habs
  rw [habs, gK, div_pow, ← pow_mul, show 20 * (2 * t) = 40 * t by ring, pow_succ, twentyIndex,
    div_div]

theorem kInt_twenty_eq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (t : ℕ) :
    kInt twentyKernel twentyIndex a b t = Jint fs20 20 a b t := by
  unfold kInt Jint
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le hab] at hx
  exact twentyKernel_integrand_eq t (by linarith [hx.1])

/-- The remainder integral from a pointwise envelope `∏|Qᵢ|^wᵢ ≤ (A·x)^20` on `[lo, hi]`. -/
theorem twentyKernel_rem_of_env {A lo hi : ℝ} (hA : 0 ≤ A) (hlo : 1 ≤ lo) (hlohi : lo ≤ hi)
    (hlen : hi - lo ≤ 1) (henv : ∀ x : ℝ, lo ≤ x → x ≤ hi → prodR fs20 x ≤ (A * x) ^ 20)
    (t : ℕ) : |kInt twentyKernel twentyIndex lo hi t| ≤ 1 * A ^ twentyIndex t := by
  rw [kInt_twenty_eq lo hi (by linarith) hlohi]
  have h0 := Jint_nonneg fs20 20 (by linarith : (0 : ℝ) < lo) hlohi t
  rw [abs_of_nonneg h0, one_mul]
  have hpt : ∀ x ∈ Icc lo hi, gK fs20 20 x ^ (2 * t) / x ≤ A ^ twentyIndex t := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hg : gK fs20 20 x ≤ A ^ 20 := by
      unfold gK
      rw [div_le_iff₀ (pow_pos hx0 20), ← mul_pow]
      exact henv x hx.1 hx.2
    have hp : gK fs20 20 x ^ (2 * t) ≤ (A ^ 20) ^ (2 * t) :=
      pow_le_pow_left₀ (gK_nonneg fs20 20 hx0) hg _
    have hx1 : 1 ≤ x := by linarith [hx.1]
    rw [← pow_mul, show 20 * (2 * t) = twentyIndex t by unfold twentyIndex; ring] at hp
    calc gK fs20 20 x ^ (2 * t) / x ≤ gK fs20 20 x ^ (2 * t) :=
          div_le_self (pow_nonneg (gK_nonneg fs20 20 hx0) _) hx1
      _ ≤ A ^ twentyIndex t := hp
  have := intervalIntegral.integral_mono_on hlohi (Jintegrand_ii fs20 20 (by linarith) hlohi t)
    intervalIntegrable_const hpt
  unfold Jint
  refine this.trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hA0 : 0 ≤ A ^ twentyIndex t := pow_nonneg hA _
  nlinarith

/-! ### Certificates (uniform grids, `native_decide`) -/

/-- `∏|Qᵢ(x)|^wᵢ ≤ (0.2254·x)^20` on `[2,3]` (sharp `e^(−1.49028) = 0.22530`). -/
theorem certRem23 : coverU fs20 20 (1127 / 5000) 2 3 8000 = true := by native_decide

/-- The same on `[3,4]`. -/
theorem certRem34 : coverU fs20 20 (1127 / 5000) 3 4 8000 = true := by native_decide

/-- `[3,4]` peak cover at `A = 0.2175` (sharp `e^(−1.52579) = 0.21742`). -/
theorem certK34 : coverU fs20 20 (2175 / 10000) 3 4 16000 = true := by native_decide

/-- Central coefficient: `∏|Qᵢ(−2.8)|^wᵢ ≤ (18·2.8)^20`. -/
theorem certCen20 : prodBnd fs20 (-(14 / 5)) 0 ≤ (18 * (14 / 5)) ^ 20 := by native_decide

/-- Ratio gap at `t = 0`: `2·0.4055·J̄₂(1) ≤ J̲₁(1)·0.2876`. -/
theorem certGap0 :
    2 * (4055 / 10000) * upSumU fs20 20 1 3 4 1500 ≤ lowSumU fs20 20 1 2 3 6000 * (2876 / 10000) := by
  native_decide

/-- Base step at `t = 1`: `2κ·J̄₁(1) ≤ J̲₁(2)`, `κ = 0.2175^40`. -/
theorem certGap1 :
    2 * (2175 / 10000) ^ 40 * upSumU fs20 20 1 2 3 6000 ≤ lowSumU fs20 20 2 2 3 6000 := by
  native_decide

/-- Windows where no factor vanishes. -/
theorem win23_20 :
    0 < prodLow fs20 ((254 / 100 + 2541 / 1000) / 2) ((2541 / 1000 - 254 / 100) / 2) := by
  native_decide

theorem win34_20 :
    0 < prodLow fs20 ((33 / 10 + 3301 / 1000) / 2) ((3301 / 1000 - 33 / 10) / 2) := by
  native_decide

/-! ### Leaves: remainders and central coefficient -/

theorem env_of_coverU {A lo hi : ℚ} {n : ℕ} (h : coverU fs20 20 A lo hi n = true) :
    ∀ x : ℝ, ((lo : ℚ) : ℝ) ≤ x → x ≤ ((hi : ℚ) : ℝ) → prodR fs20 x ≤ (((A : ℚ) : ℝ) * x) ^ 20 :=
  coverU_sound h

/-- **Leaf (remainder on `[2,3]`).** `|∫₂³ H_t/x^(N+1)| ≤ 0.2254^N`. -/
theorem twentyKernel_rem₁ (t : ℕ) :
    |kInt twentyKernel twentyIndex 2 3 t| ≤ 1 * (1127 / 5000 : ℝ) ^ twentyIndex t := by
  have h := env_of_coverU certRem23
  push_cast at h
  exact twentyKernel_rem_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num) h t

/-- **Leaf (remainder on `[3,4]`).** -/
theorem twentyKernel_rem₂ (t : ℕ) :
    |kInt twentyKernel twentyIndex 3 4 t| ≤ 1 * (1127 / 5000 : ℝ) ^ twentyIndex t := by
  have h := env_of_coverU certRem34
  push_cast at h
  exact twentyKernel_rem_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num) h t

theorem twentyKernel_altNonneg (t : ℕ) : AltNonneg (twentyKernel t) := by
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
  have e : ∀ (Q : ℤ[X]) (w : ℕ), Q ^ (2 * w * t) = (Q ^ 2) ^ (w * t) := fun Q w => by
    rw [← pow_mul]; congr 1; ring
  rw [twentyKernel, e rhinLiteQ1, e rhinLiteQ2, e rhinLiteQ3, e rhinLiteQ4, e rhinLiteQ5,
    e rhinLiteQ6]
  exact ((((((s1.pow _).mul (s2.pow _)).mul (s3.pow _)).mul (s4.pow _)).mul
    ((s5.pow 2).pow _)).mul ((s6.pow 2).pow _))

/-- **Leaf (central coefficient).** `|[x^N] H_t| ≤ 18^N` (sharp `e^2.88816 = 17.961`). -/
theorem twentyKernel_cen (t : ℕ) :
    |kCen twentyKernel twentyIndex t| ≤ 1 * (18 : ℝ) ^ twentyIndex t := by
  have hρR : (0 : ℝ) < ((14 / 5 : ℚ) : ℝ) := by norm_num
  have hEven : Even (twentyIndex t) := ⟨20 * t, by rw [twentyIndex]; ring⟩
  have hc0 : (0 : ℝ) ≤ kCen twentyKernel twentyIndex t := by
    have := twentyKernel_altNonneg t (twentyIndex t)
    rw [hEven.neg_one_pow, one_mul] at this
    unfold kCen; exact_mod_cast this
  have h1 := coeff_mul_pow_le_eval_neg (twentyKernel_altNonneg t) hρR hEven
  have h2 : ((twentyKernel t).map (Int.castRingHom ℝ)).eval (-((14 / 5 : ℚ) : ℝ))
      ≤ ((18 : ℝ) * ((14 / 5 : ℚ) : ℝ)) ^ twentyIndex t := by
    refine (le_abs_self _).trans ?_
    rw [abs_twentyKernel_eval]
    have hpt : prodR fs20 (-((14 / 5 : ℚ) : ℝ)) ≤ ((18 : ℝ) * ((14 / 5 : ℚ) : ℝ)) ^ 20 := by
      have := prodR_le_prodBnd fs20 (-(14 / 5)) 0 (x := -((14 / 5 : ℚ) : ℝ)) (by push_cast; simp)
      have h' : ((prodBnd fs20 (-(14 / 5)) 0 : ℚ) : ℝ) ≤ (((18 * (14 / 5)) ^ 20 : ℚ) : ℝ) := by
        exact_mod_cast certCen20
      push_cast at h' this ⊢
      linarith
    calc prodR fs20 (-((14 / 5 : ℚ) : ℝ)) ^ (2 * t)
        ≤ (((18 : ℝ) * ((14 / 5 : ℚ) : ℝ)) ^ 20) ^ (2 * t) :=
          pow_le_pow_left₀ (prodR_nonneg _ _) hpt _
      _ = ((18 : ℝ) * ((14 / 5 : ℚ) : ℝ)) ^ twentyIndex t := by
          rw [← pow_mul, twentyIndex]; ring_nf
  rw [abs_of_nonneg hc0, one_mul]
  have h3 : kCen twentyKernel twentyIndex t * ((14 / 5 : ℚ) : ℝ) ^ twentyIndex t
      ≤ (18 : ℝ) ^ twentyIndex t * ((14 / 5 : ℚ) : ℝ) ^ twentyIndex t := by
    unfold kCen; rw [← mul_pow]; exact h1.trans h2
  exact le_of_mul_le_mul_right h3 (pow_pos hρR _)

/-! ### Non-degeneracy -/

theorem twentyKernel_I₁_pos (t : ℕ) : 0 < kInt twentyKernel twentyIndex 2 3 t := by
  rw [kInt_twenty_eq 2 3 (by norm_num) (by norm_num) t]
  exact Jint_pos_of_window fs20 20 (u := 254 / 100) (v := 2541 / 1000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) win23_20 t

theorem twentyKernel_I₂_pos (t : ℕ) : 0 < kInt twentyKernel twentyIndex 3 4 t := by
  rw [kInt_twenty_eq 3 4 (by norm_num) (by norm_num) t]
  exact Jint_pos_of_window fs20 20 (u := 33 / 10) (v := 3301 / 1000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) win34_20 t

theorem Jint_twenty_decay {lo hi : ℚ} {n : ℕ}
    (hcert : coverU fs20 20 (1127 / 5000) lo hi n = true) (hlo : (1 : ℝ) ≤ lo)
    (hlohi : (lo : ℝ) ≤ hi) (t : ℕ) :
    16 * Jint fs20 20 lo hi (t + 1) ≤ Jint fs20 20 lo hi t := by
  have h := Jint_step_le fs20 20 (by linarith) hlohi
    (gK_sq_le_of_coverU hcert hlo (by norm_num)) t
  have h0 := Jint_nonneg fs20 20 (by linarith : (0 : ℝ) < lo) hlohi t
  have hs : 16 * ((((1127 / 5000 : ℚ) : ℝ)) ^ 20) ^ 2 ≤ 1 := by norm_num
  generalize ((((1127 / 5000 : ℚ) : ℝ)) ^ 20) ^ 2 = κ at h hs
  nlinarith [mul_le_mul_of_nonneg_right hs h0]

theorem twentyKernel_I₁_decay (t : ℕ) :
    16 * kInt twentyKernel twentyIndex 2 3 (t + 1) ≤ kInt twentyKernel twentyIndex 2 3 t := by
  rw [kInt_twenty_eq 2 3 (by norm_num) (by norm_num), kInt_twenty_eq 2 3 (by norm_num) (by norm_num)]
  have := Jint_twenty_decay certRem23 (by norm_num) (by norm_num) t
  simpa using this

theorem twentyKernel_I₂_decay (t : ℕ) :
    16 * kInt twentyKernel twentyIndex 3 4 (t + 1) ≤ kInt twentyKernel twentyIndex 3 4 t := by
  rw [kInt_twenty_eq 3 4 (by norm_num) (by norm_num), kInt_twenty_eq 3 4 (by norm_num) (by norm_num)]
  have := Jint_twenty_decay certRem34 (by norm_num) (by norm_num) t
  simpa using this

/-- `κ = 0.2175^40`. -/
noncomputable def κ20 : ℝ := (((2175 / 10000 : ℚ) ^ 40 : ℚ) : ℝ)

theorem κ20_pos : 0 < κ20 := by unfold κ20; positivity

/-- `[3,4]` peak step: `J₂(t+1) ≤ κ·J₂(t)`. -/
theorem twentyKernel_J₂_peak (t : ℕ) :
    Jint fs20 20 3 4 (t + 1) ≤ κ20 * Jint fs20 20 3 4 t := by
  have hb := gK_sq_le_of_coverU certK34 (by norm_num) (by norm_num)
  have hκ : ((((2175 / 10000 : ℚ) : ℝ)) ^ 20) ^ 2 = κ20 := by unfold κ20; push_cast; ring
  rw [hκ] at hb
  have := Jint_step_le fs20 20 (a := ((3 : ℚ) : ℝ)) (b := ((4 : ℚ) : ℝ)) (by norm_num)
    (by norm_num) hb t
  simpa using this

theorem log_three_halves_le : Real.log (3 / 2) ≤ 4055 / 10000 := by
  have h2 := FirstCrossing.log_two_bounds
  have h3 := FirstCrossing.log_three_bounds
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [h2.1, h3.2]

theorem log_four_thirds_ge : 2876 / 10000 ≤ Real.log (4 / 3) := by
  have h2 := FirstCrossing.log_two_bounds
  have h3 := FirstCrossing.log_three_bounds
  rw [Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith [h2.1, h3.2]

/-- Ratio gap at `t = 0`. -/
theorem twentyKernel_gap_zero :
    2 * (Jint fs20 20 2 3 0 * Jint fs20 20 3 4 1) ≤ Jint fs20 20 2 3 1 * Jint fs20 20 3 4 0 := by
  rw [Jint_zero fs20 20 (by norm_num) (by norm_num), Jint_zero fs20 20 (by norm_num) (by norm_num)]
  have hU := Jint_le_upSumU fs20 20 1 (lo := 3) (hi := 4) (n := 1500) (by norm_num) (by norm_num)
    (by norm_num)
  have hL := lowSumU_le_Jint fs20 20 1 (lo := 2) (hi := 3) (n := 6000) (by norm_num) (by norm_num)
    (by norm_num)
  have hc : ((2 * (4055 / 10000) * upSumU fs20 20 1 3 4 1500 : ℚ) : ℝ)
      ≤ ((lowSumU fs20 20 1 2 3 6000 * (2876 / 10000) : ℚ) : ℝ) := by exact_mod_cast certGap0
  push_cast at hU hL hc
  have hJ2 := Jint_nonneg fs20 20 (a := 3) (b := 4) (by norm_num) (by norm_num) 1
  have hl1 := log_three_halves_le
  have hl2 := log_four_thirds_ge
  have hlog32 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hLnn : (0 : ℝ) ≤ (lowSumU fs20 20 1 2 3 6000 : ℝ) := by
    have := Jint_nonneg fs20 20 (a := 2) (b := 3) (by norm_num) (by norm_num) 1
    have hpos : (0 : ℝ) ≤ 2 * (4055 / 10000) * (upSumU fs20 20 1 3 4 1500 : ℝ) := by
      nlinarith
    nlinarith
  have hJ1 := Jint_nonneg fs20 20 (a := 2) (b := 3) (by norm_num) (by norm_num) 1
  rw [show ((3 : ℝ) / 2) = 3 / 2 from rfl, show ((4 : ℝ) / 3) = 4 / 3 from rfl]
  calc 2 * (Real.log (3 / 2) * Jint fs20 20 3 4 1)
      ≤ 2 * ((4055 / 10000) * (upSumU fs20 20 1 3 4 1500 : ℝ)) := by
        have := mul_le_mul hl1 hU hJ2 (by norm_num)
        linarith
    _ ≤ (lowSumU fs20 20 1 2 3 6000 : ℝ) * (2876 / 10000) := by linarith
    _ ≤ Jint fs20 20 2 3 1 * Real.log (4 / 3) := mul_le_mul hL hl2 (by norm_num) hJ1

/-- Base step at `t = 1`: `2κ·J₁(1) ≤ J₁(2)`. -/
theorem twentyKernel_J₁_base : 2 * κ20 * Jint fs20 20 2 3 1 ≤ Jint fs20 20 2 3 2 := by
  have hU := Jint_le_upSumU fs20 20 1 (lo := 2) (hi := 3) (n := 6000) (by norm_num) (by norm_num)
    (by norm_num)
  have hL := lowSumU_le_Jint fs20 20 2 (lo := 2) (hi := 3) (n := 6000) (by norm_num) (by norm_num)
    (by norm_num)
  have hc : ((2 * (2175 / 10000) ^ 40 * upSumU fs20 20 1 2 3 6000 : ℚ) : ℝ)
      ≤ ((lowSumU fs20 20 2 2 3 6000 : ℚ) : ℝ) := by exact_mod_cast certGap1
  have hκ : κ20 = (((2175 / 10000 : ℚ) ^ 40 : ℚ) : ℝ) := rfl
  push_cast at hU hL hc hκ
  rw [hκ]
  have hk0 : (0 : ℝ) ≤ 2 * (2175 / 10000) ^ 40 := by positivity
  calc 2 * (2175 / 10000 : ℝ) ^ 40 * Jint fs20 20 2 3 1
      ≤ 2 * (2175 / 10000 : ℝ) ^ 40 * (upSumU fs20 20 1 2 3 6000 : ℝ) :=
        mul_le_mul_of_nonneg_left (by simpa using hU) hk0
    _ ≤ _ := hc
    _ ≤ _ := by simpa using hL

/-- `[2,3]` lower steps for `t ≥ 1`. -/
theorem twentyKernel_J₁_lower (s : ℕ) :
    2 * κ20 * Jint fs20 20 2 3 (1 + s) ≤ Jint fs20 20 2 3 (1 + s + 1) :=
  (Jint_lower_step_from fs20 20 (a := 2) (b := 3) (by norm_num) (by norm_num)
    (mul_pos two_pos κ20_pos) 1
    (Jint_pos_of_window fs20 20 (u := 254 / 100) (v := 2541 / 1000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) win23_20 1)
    twentyKernel_J₁_base s).2

/-- **Leaf (ratio gap), proved for every `t`.** -/
theorem twentyKernel_ratio_gap (t : ℕ) :
    2 * (kInt twentyKernel twentyIndex 2 3 t * kInt twentyKernel twentyIndex 3 4 (t + 1))
      ≤ kInt twentyKernel twentyIndex 2 3 (t + 1) * kInt twentyKernel twentyIndex 3 4 t := by
  simp only [kInt_twenty_eq 2 3 (by norm_num) (by norm_num),
    kInt_twenty_eq 3 4 (by norm_num) (by norm_num)]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact twentyKernel_gap_zero
  · obtain ⟨s, rfl⟩ : ∃ s, t = 1 + s := ⟨t - 1, by omega⟩
    exact rhinLite_ratio_gap_of_step_bounds (Jint_nonneg fs20 20 (by norm_num) (by norm_num) _)
      (Jint_nonneg fs20 20 (by norm_num) (by norm_num) _) (twentyKernel_J₂_peak (1 + s))
      (twentyKernel_J₁_lower s)

/-! ### Central growth -/

theorem twentyKernel_succ (t : ℕ) : twentyKernel (t + 1) = twentyKernel t * twentyKernel 1 := by
  simp only [twentyKernel, mul_add, mul_one, pow_add]; ring

/-- `c(1) ≥ 16`, from the single convolution term `x²`-parts of `(Q₁²)^14, (Q₄²)^2, Q₅², Q₆²`
and constant parts of `(Q₂²)^11, (Q₃²)^9`. -/
theorem twentyKernel_cen_one : 16 ≤ altC (twentyKernel 1) 40 := by
  have e1 : rhinLiteQ1 ^ 2 = C 1 * X ^ 2 + C (-6) * X + C 9 := by simp [rhinLiteQ1]; ring
  have e2 : rhinLiteQ2 ^ 2 = C 1 * X ^ 2 + C (-4) * X + C 4 := by simp [rhinLiteQ2]; ring
  have e3 : rhinLiteQ3 ^ 2 = C 1 * X ^ 2 + C (-8) * X + C 16 := by simp [rhinLiteQ3]; ring
  have e4 : rhinLiteQ4 ^ 2 = C 25 * X ^ 2 + C (-120) * X + C 144 := by simp [rhinLiteQ4]; ring
  have e5 : rhinLiteQ5 = C 17 * X ^ 2 + C (-102) * X + C 144 := by simp [rhinLiteQ5]; ring
  have e6 : rhinLiteQ6 = C 19 * X ^ 2 + C (-108) * X + C 144 := by simp [rhinLiteQ6]; ring
  have s1 := altNonneg_of_deg2 1 (-6) 9 e1 (by norm_num) (by norm_num) (by norm_num)
  have s2 := altNonneg_of_deg2 1 (-4) 4 e2 (by norm_num) (by norm_num) (by norm_num)
  have s3 := altNonneg_of_deg2 1 (-8) 16 e3 (by norm_num) (by norm_num) (by norm_num)
  have s4 := altNonneg_of_deg2 25 (-120) 144 e4 (by norm_num) (by norm_num) (by norm_num)
  have s5 := altNonneg_of_deg2 17 (-102) 144 e5 (by norm_num) (by norm_num) (by norm_num)
  have s6 := altNonneg_of_deg2 19 (-108) 144 e6 (by norm_num) (by norm_num) (by norm_num)
  have b1 : (1 : ℤ) ^ 14 ≤ altC ((rhinLiteQ1 ^ 2) ^ 14) (14 * 2) := by
    have := altC_pow_ge s1 2 14; rwa [(altC_of_deg2 1 (-6) 9 e1).2.2] at this
  have b4 : (25 : ℤ) ^ 2 ≤ altC ((rhinLiteQ4 ^ 2) ^ 2) (2 * 2) := by
    have := altC_pow_ge s4 2 2; rwa [(altC_of_deg2 25 (-120) 144 e4).2.2] at this
  have b5 : (17 : ℤ) ^ 2 ≤ altC (rhinLiteQ5 ^ 2) (2 * 2) := by
    have := altC_pow_ge s5 2 2; rwa [(altC_of_deg2 17 (-102) 144 e5).2.2] at this
  have b6 : (19 : ℤ) ^ 2 ≤ altC (rhinLiteQ6 ^ 2) (2 * 2) := by
    have := altC_pow_ge s6 2 2; rwa [(altC_of_deg2 19 (-108) 144 e6).2.2] at this
  have b2 : (4 : ℤ) ^ 11 ≤ altC ((rhinLiteQ2 ^ 2) ^ 11) (11 * 0) := by
    have := altC_pow_ge s2 0 11; rwa [(altC_of_deg2 1 (-4) 4 e2).1] at this
  have b3 : (16 : ℤ) ^ 9 ≤ altC ((rhinLiteQ3 ^ 2) ^ 9) (9 * 0) := by
    have := altC_pow_ge s3 0 9; rwa [(altC_of_deg2 1 (-8) 16 e3).1] at this
  have c1 := altC_mul_ge' (s1.pow 14) (s4.pow 2) (by positivity) (by positivity) b1 b4
  have c2 := altC_mul_ge' ((s1.pow 14).mul (s4.pow 2)) (s5.pow 2) (by positivity)
    (by positivity) c1 b5
  have c3 := altC_mul_ge' (((s1.pow 14).mul (s4.pow 2)).mul (s5.pow 2)) (s6.pow 2)
    (by positivity) (by positivity) c2 b6
  have c4 := altC_mul_ge' ((((s1.pow 14).mul (s4.pow 2)).mul (s5.pow 2)).mul (s6.pow 2))
    (s2.pow 11) (by positivity) (by positivity) c3 b2
  have c5 := altC_mul_ge'
    (((((s1.pow 14).mul (s4.pow 2)).mul (s5.pow 2)).mul (s6.pow 2)).mul (s2.pow 11))
    (s3.pow 9) (by positivity) (by positivity) c4 b3
  have hpoly : twentyKernel 1 = (rhinLiteQ1 ^ 2) ^ 14 * (rhinLiteQ4 ^ 2) ^ 2
      * rhinLiteQ5 ^ 2 * rhinLiteQ6 ^ 2 * (rhinLiteQ2 ^ 2) ^ 11 * (rhinLiteQ3 ^ 2) ^ 9 := by
    simp only [twentyKernel, tw1, tw2, tw3, tw4, tw5, tw6]; ring
  have hidx : 14 * 2 + 2 * 2 + 2 * 2 + 2 * 2 + 11 * 0 + 9 * 0 = 40 := by norm_num
  rw [hpoly, ← hidx]
  refine le_trans ?_ c5
  norm_num

theorem kCen_twenty_eq (t : ℕ) :
    kCen twentyKernel twentyIndex t = (altC (twentyKernel t) (40 * t) : ℝ) := by
  unfold kCen altC twentyIndex
  rw [show 40 * t = 2 * (20 * t) by ring, pow_mul]
  simp

/-- **Leaf (central growth).** `16·c(t) ≤ c(t+1)`. -/
theorem twentyKernel_cen_growth (t : ℕ) :
    16 * kCen twentyKernel twentyIndex t ≤ kCen twentyKernel twentyIndex (t + 1) := by
  rw [kCen_twenty_eq, kCen_twenty_eq]
  have hA := twentyKernel_altNonneg t
  have hB := twentyKernel_altNonneg 1
  have h1 := altC_mul_ge hA hB (40 * t) 40
  rw [← twentyKernel_succ, show 40 * t + 40 = 40 * (t + 1) by ring] at h1
  have h0 : 0 ≤ altC (twentyKernel t) (40 * t) := hA _
  have h16 := twentyKernel_cen_one
  have : 16 * altC (twentyKernel t) (40 * t) ≤ altC (twentyKernel (t + 1)) (40 * (t + 1)) := by
    nlinarith
  exact_mod_cast this

theorem twentyKernel_cen_pos (t : ℕ) : 0 < kCen twentyKernel twentyIndex t := by
  induction t with
  | zero =>
    rw [kCen_twenty_eq]
    have : twentyKernel 0 = 1 := by simp [twentyKernel]
    rw [this]; simp [altC]
  | succ n ih => have := twentyKernel_cen_growth n; linarith

/-- **Non-degeneracy of the weight-`20` kernel, proved.** -/
theorem twentyKernel_det (t₀ : ℕ) : (kMatrix twentyKernel twentyIndex t₀).det ≠ 0 :=
  kernel_det_ne_zero twentyKernel twentyIndex twentyKernel_cen_pos twentyKernel_I₁_pos
    twentyKernel_I₂_pos twentyKernel_I₁_decay twentyKernel_I₂_decay twentyKernel_cen_growth
    twentyKernel_ratio_gap t₀

end CollatzMoonshot.FrontA.TwoLog
