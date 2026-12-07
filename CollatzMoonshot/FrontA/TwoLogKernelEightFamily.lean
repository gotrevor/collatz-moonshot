/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelEightBounds
import CollatzMoonshot.FrontA.TwoLogMoment

/-!
# A same-index family from the every-index eighth-factor kernel

At each `t`, the three polynomials `144 X^i H_(t+323)`, `i = 0,1,2`, use the
same denominator index `2(t+323)+2`. Their integrals are the first three
moments of one nonnegative density. The factor `144 = 12^2` supplies the two
extra powers needed by the common content condition.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real Polynomial Set

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Strict alternating positivity through the degree of a polynomial. -/
def AltStrict (p : ℤ[X]) : Prop :=
  ∀ k, k ≤ p.natDegree → 0 < altC p k

namespace AltStrict

theorem ne_zero {p : ℤ[X]} (hp : AltStrict p) : p ≠ 0 := by
  intro h
  have hpos := hp 0 (Nat.zero_le _)
  simp [h, altC] at hpos

theorem altNonneg {p : ℤ[X]} (hp : AltStrict p) : AltNonneg p := by
  intro k
  by_cases hk : k ≤ p.natDegree
  · exact (hp k hk).le
  · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := k) (by omega)
    simp [altC, hz]

theorem one : AltStrict (1 : ℤ[X]) := by
  intro k hk
  have : k = 0 := by simpa using hk
  subst k
  norm_num [altC]

theorem mul {p q : ℤ[X]} (hp : AltStrict p) (hq : AltStrict q) :
    AltStrict (p * q) := by
  intro k hk
  have hdeg := Polynomial.natDegree_mul hp.ne_zero hq.ne_zero
  rw [hdeg] at hk
  by_cases hkp : k ≤ p.natDegree
  · have hterm : 0 < altC p k * altC q 0 :=
      mul_pos (hp k hkp) (hq 0 (Nat.zero_le _))
    have hconv := altC_mul_ge hp.altNonneg hq.altNonneg k 0
    simpa using hterm.trans_le hconv
  · have hpk : p.natDegree ≤ k := by omega
    have hj : k - p.natDegree ≤ q.natDegree := by omega
    have hterm : 0 < altC p p.natDegree * altC q (k - p.natDegree) :=
      mul_pos (hp _ le_rfl) (hq _ hj)
    have hconv := altC_mul_ge hp.altNonneg hq.altNonneg
      p.natDegree (k - p.natDegree)
    have hsum : p.natDegree + (k - p.natDegree) = k := Nat.add_sub_of_le hpk
    rw [hsum] at hconv
    exact hterm.trans_le hconv

theorem pow {p : ℤ[X]} (hp : AltStrict p) : ∀ n, AltStrict (p ^ n)
  | 0 => by simpa using one
  | n + 1 => by rw [pow_succ]; exact (hp.pow n).mul hp

end AltStrict

private theorem q1sq_altStrict : AltStrict (rhinLiteQ1 ^ 2) := by
  have he : rhinLiteQ1 ^ 2 = C 1 * X ^ 2 + C (-6) * X + C 9 := by
    simp [rhinLiteQ1]
    ring
  rw [he]
  intro k hk
  have hd : (C (1 : ℤ) * X ^ 2 + C (-6) * X + C 9).natDegree = 2 := by
    compute_degree!
  rw [hd] at hk
  interval_cases k <;> norm_num [altC, Polynomial.coeff_X]

private theorem q2sq_altStrict : AltStrict (rhinLiteQ2 ^ 2) := by
  have he : rhinLiteQ2 ^ 2 = C 1 * X ^ 2 + C (-4) * X + C 4 := by
    simp [rhinLiteQ2]
    ring
  rw [he]
  intro k hk
  have hd : (C (1 : ℤ) * X ^ 2 + C (-4) * X + C 4).natDegree = 2 := by
    compute_degree!
  rw [hd] at hk
  interval_cases k <;> norm_num [altC, Polynomial.coeff_X]

private theorem q3sq_altStrict : AltStrict (rhinLiteQ3 ^ 2) := by
  have he : rhinLiteQ3 ^ 2 = C 1 * X ^ 2 + C (-8) * X + C 16 := by
    simp [rhinLiteQ3]
    ring
  rw [he]
  intro k hk
  have hd : (C (1 : ℤ) * X ^ 2 + C (-8) * X + C 16).natDegree = 2 := by
    compute_degree!
  rw [hd] at hk
  interval_cases k <;> norm_num [altC, Polynomial.coeff_X]

private theorem q4sq_altStrict : AltStrict (rhinLiteQ4 ^ 2) := by
  have he : rhinLiteQ4 ^ 2 = C 25 * X ^ 2 + C (-120) * X + C 144 := by
    simp [rhinLiteQ4]
    ring
  rw [he]
  intro k hk
  have hd : (C (25 : ℤ) * X ^ 2 + C (-120) * X + C 144).natDegree = 2 := by
    compute_degree!
  rw [hd] at hk
  interval_cases k <;> norm_num [altC, Polynomial.coeff_X]

private theorem q5_altStrict : AltStrict rhinLiteQ5 := by
  intro k hk
  have hd : rhinLiteQ5.natDegree = 2 := by
    rw [rhinLiteQ5]
    compute_degree!
  rw [hd] at hk
  interval_cases k <;> norm_num [altC, rhinLiteQ5, Polynomial.coeff_X]

private theorem q6_altStrict : AltStrict rhinLiteQ6 := by
  intro k hk
  have hd : rhinLiteQ6.natDegree = 2 := by
    rw [rhinLiteQ6]
    compute_degree!
  rw [hd] at hk
  interval_cases k <;> norm_num [altC, rhinLiteQ6, Polynomial.coeff_X]

private theorem q7_altStrict : AltStrict kQ7 := by
  intro k hk
  have hd : kQ7.natDegree = 2 := by
    rw [kQ7]
    compute_degree!
  rw [hd] at hk
  interval_cases k <;> norm_num [altC, kQ7, Polynomial.coeff_X]

private theorem q8_altStrict : AltStrict kQ8 := by
  intro k hk
  have hd : kQ8.natDegree = 2 := by
    rw [kQ8]
    compute_degree!
  rw [hd] at hk
  interval_cases k <;> norm_num [altC, kQ8, Polynomial.coeff_X]

/-- Every coefficient of the eighth-factor kernel is nonzero with the
expected alternating sign, all the way through its exact degree. -/
theorem eightKernel_altStrict (n : ℕ) : AltStrict (eightKernel n) := by
  have e : ∀ (Q : ℤ[X]) (w : ℕ), Q ^ (2 * w) = (Q ^ 2) ^ w := fun Q w => by
    rw [pow_mul]
  rw [eightKernel, e rhinLiteQ1, e rhinLiteQ2, e rhinLiteQ3, e rhinLiteQ4]
  exact (((((((q1sq_altStrict.pow _).mul (q2sq_altStrict.pow _)).mul
    (q3sq_altStrict.pow _)).mul (q4sq_altStrict.pow _)).mul
    (q5_altStrict.pow _)).mul (q6_altStrict.pow _)).mul
    (q7_altStrict.pow _)).mul (q8_altStrict.pow _)

attribute [local irreducible] eightKernel

/-- Common denominator index for the three same-index rows. -/
def e8FamilyIndex (t : ℕ) : ℕ := 2 * (t + 323) + 2

/-- Row `i` of the shifted polynomial family. Only `i = 0,1,2` is used. -/
noncomputable def e8ShiftPoly (i t : ℕ) : ℤ[X] :=
  C 144 * (X ^ i * eightKernel (t + 323))

theorem e8ShiftPoly_natDegree (i t : ℕ) :
    (e8ShiftPoly i t).natDegree = 2 * (2 * (t + 323)) + i := by
  rw [e8ShiftPoly, Polynomial.natDegree_C_mul (by norm_num),
    Polynomial.natDegree_X_pow_mul i (eightKernel_altStrict _).ne_zero,
    eightKernel_natDegree]

theorem e8ShiftPoly_map_natDegree (i t : ℕ) :
    ((e8ShiftPoly i t).map (Int.castRingHom ℝ)).natDegree =
      2 * (2 * (t + 323)) + i := by
  rw [Polynomial.natDegree_map_eq_of_injective (by exact_mod_cast Int.cast_injective),
    e8ShiftPoly_natDegree]

theorem e8ShiftPoly_degree_le (i t : ℕ) (hi : i ≤ 2) :
    ((e8ShiftPoly i t).map (Int.castRingHom ℝ)).natDegree ≤ 2 * e8FamilyIndex t := by
  rw [e8ShiftPoly_map_natDegree]
  simp only [e8FamilyIndex]
  omega

theorem e8ShiftPoly_index_le_degree (i t : ℕ) :
    e8FamilyIndex t ≤ ((e8ShiftPoly i t).map (Int.castRingHom ℝ)).natDegree := by
  rw [e8ShiftPoly_map_natDegree]
  simp only [e8FamilyIndex]
  omega

/-- `144 = 12^2` upgrades the original content to the common index. -/
theorem e8ShiftPoly_content (i t j : ℕ) (hi : i ≤ 2) :
    (12 : ℤ) ^ (e8FamilyIndex t - j) ∣ (e8ShiftPoly i t).coeff j := by
  rw [e8ShiftPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  by_cases hij : i ≤ j
  · rw [if_pos hij]
    have hH := eightKernel_content (t + 323) (j - i)
    calc
      (12 : ℤ) ^ (e8FamilyIndex t - j) ∣
          12 ^ (2 + (2 * (t + 323) - (j - i))) :=
        pow_dvd_pow 12 (by simp only [e8FamilyIndex]; omega)
      _ = 144 * 12 ^ (2 * (t + 323) - (j - i)) := by rw [pow_add]; norm_num
      _ ∣ 144 * (eightKernel (t + 323)).coeff (j - i) := mul_dvd_mul_left 144 hH
  · rw [if_neg hij, mul_zero]
    exact dvd_zero _

/-- Each shifted row produces integer linear forms with one common lcm. -/
theorem e8ShiftPoly_forms (i : ℕ) (hi : i ≤ 2) (t : ℕ) :
    ∃ A₁ A₂ : ℤ,
      (Nat.lcmUpto (e8FamilyIndex t) : ℝ) *
          kInt (e8ShiftPoly i) e8FamilyIndex 2 3 t =
        (A₁ : ℝ) +
          ((Nat.lcmUpto (e8FamilyIndex t) *
            (e8ShiftPoly i t).coeff (e8FamilyIndex t) : ℤ) : ℝ) * Real.log (3 / 2) ∧
      (Nat.lcmUpto (e8FamilyIndex t) : ℝ) *
          kInt (e8ShiftPoly i) e8FamilyIndex 3 4 t =
        (A₂ : ℝ) +
          ((Nat.lcmUpto (e8FamilyIndex t) *
            (e8ShiftPoly i t).coeff (e8FamilyIndex t) : ℤ) : ℝ) * Real.log (4 / 3) := by
  exact kernel_forms (e8ShiftPoly i) e8FamilyIndex
    (fun u => e8ShiftPoly_degree_le i u hi)
    (fun u => e8ShiftPoly_index_le_degree i u)
    (fun u j => e8ShiftPoly_content i u j hi) t

theorem e8ShiftPoly_central_coeff (i t : ℕ) (hi : i ≤ 2) :
    (e8ShiftPoly i t).coeff (e8FamilyIndex t) =
      144 * (eightKernel (t + 323)).coeff (e8FamilyIndex t - i) := by
  rw [e8ShiftPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos]
  simp only [e8FamilyIndex]
  omega

/-- The three common-index coefficients have strict signs `+, -, +`. -/
theorem e8ShiftPoly_central_signs (t : ℕ) :
    0 < (e8ShiftPoly 0 t).coeff (e8FamilyIndex t) ∧
    (e8ShiftPoly 1 t).coeff (e8FamilyIndex t) < 0 ∧
    0 < (e8ShiftPoly 2 t).coeff (e8FamilyIndex t) := by
  -- Keep the kernel index syntactically identical throughout. A local `let n`
  -- followed by `change` caused kernel reduction of the large polynomial.
  have h0 := eightKernel_altStrict (t + 323) (2 * (t + 323) + 2)
    (by rw [eightKernel_natDegree]; omega)
  have h1 := eightKernel_altStrict (t + 323) (2 * (t + 323) + 1)
    (by rw [eightKernel_natDegree]; omega)
  have h2 := eightKernel_altStrict (t + 323) (2 * (t + 323))
    (by rw [eightKernel_natDegree]; omega)
  simp [altC, pow_add, pow_mul] at h0 h1 h2
  rw [e8ShiftPoly_central_coeff 0 t (by norm_num),
    e8ShiftPoly_central_coeff 1 t (by norm_num),
    e8ShiftPoly_central_coeff 2 t (by norm_num)]
  have e0 : e8FamilyIndex t - 0 = 2 * (t + 323) + 2 := rfl
  have e1 : e8FamilyIndex t - 1 = 2 * (t + 323) + 1 := by
    simp only [e8FamilyIndex]; omega
  have e2 : e8FamilyIndex t - 2 = 2 * (t + 323) := by
    simp only [e8FamilyIndex]; omega
  rw [e0, e1, e2]
  omega

end CollatzMoonshot.FrontA.TwoLog
