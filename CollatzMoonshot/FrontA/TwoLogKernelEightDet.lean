/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelEightFamily

/-!
# Nondegeneracy of the eighth-factor family at every index

The three shifted integrals are moments of one nonnegative density. Positive
mass in each interval and the alternating central signs make the determinant
strictly positive. Consequently a nonzero integer triple has a nonvanishing
elimination integer among the three rows at the same index.
-/

namespace CollatzMoonshot.FrontA.TwoLog
open Real Polynomial Set

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

-- Keep unification from expanding the polynomial or the fixed-offset exponent.
attribute [local irreducible] eightKernel e8FamilyIndex

/-- The common density whose first three moments are the shifted integrals. -/
noncomputable def e8Density (t : ℕ) (x : ℝ) : ℝ :=
  144 * ((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x /
    x ^ (e8FamilyIndex t + 1)

theorem e8Density_continuousOn (t : ℕ) : ContinuousOn (e8Density t) (Icc 2 4) := by
  unfold e8Density
  have hp : ContinuousOn
      (fun x : ℝ => ((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x) (Icc 2 4) :=
    (Polynomial.continuous _).continuousOn
  refine (hp.const_mul 144).div (continuousOn_id.pow _) ?_
  intro x hx
  exact pow_ne_zero _ (by linarith [hx.1])

theorem e8Density_nonneg (t : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ e8Density t x :=
  div_nonneg (mul_nonneg (by norm_num) (eightKernel_eval_nonneg _ _))
    (pow_nonneg hx _)

/-- Neither midpoint is a root of any of the eight factors. -/
theorem eightKernel_eval_pos_midpoints (n : ℕ) :
    0 < ((eightKernel n).map (Int.castRingHom ℝ)).eval (5/2) ∧
    0 < ((eightKernel n).map (Int.castRingHom ℝ)).eval (7/2) := by
  have h (y : ℝ) (hy : y ≠ 0) (k : ℕ) : 0 < y ^ (2 * k) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hy) _
  constructor <;>
    simp only [eightKernel, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.eval_mul, Polynomial.eval_pow] <;>
    repeat' apply mul_pos
  all_goals apply h
  all_goals norm_num [rhinLiteQ1, rhinLiteQ2, rhinLiteQ3, rhinLiteQ4,
    rhinLiteQ5, rhinLiteQ6, kQ7, kQ8]

theorem e8Density_pos (t : ℕ) {x : ℝ} (hx : 0 < x)
    (hK : 0 < ((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x) :
    0 < e8Density t x := by
  have hn : 0 < 144 * ((eightKernel (t + 323)).map (Int.castRingHom ℝ)).eval x :=
    mul_pos (by norm_num) hK
  have hd : 0 < x ^ (e8FamilyIndex t + 1) := pow_pos hx _
  simpa only [e8Density] using div_pos hn hd

attribute [local irreducible] e8Density

theorem e8Density_pos_midpoints (t : ℕ) :
    0 < e8Density t (5/2) ∧ 0 < e8Density t (7/2) := by
  obtain ⟨h5, h7⟩ := eightKernel_eval_pos_midpoints (t + 323)
  exact ⟨e8Density_pos t (by norm_num) h5, e8Density_pos t (by norm_num) h7⟩

/-- The row shift is multiplication by the corresponding moment weight. -/
theorem e8ShiftPoly_integrand (i t : ℕ) (x : ℝ) :
    ((e8ShiftPoly i t).map (Int.castRingHom ℝ)).eval x /
      x ^ (e8FamilyIndex t + 1) = x ^ i * e8Density t x := by
  simp [e8ShiftPoly, e8Density]
  ring

theorem e8ShiftPoly_moment (i t : ℕ) (a b : ℝ) :
    kInt (e8ShiftPoly i) e8FamilyIndex a b t =
      ∫ x in a..b, x ^ i * e8Density t x := by
  unfold kInt
  apply intervalIntegral.integral_congr
  intro x _
  exact e8ShiftPoly_integrand i t x

/-- Matrix of three shifts, all at the common index `e8FamilyIndex t`. -/
noncomputable def e8FamilyMatrix (t : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![kCen (e8ShiftPoly 0) e8FamilyIndex t,
        kInt (e8ShiftPoly 0) e8FamilyIndex 2 3 t,
        kInt (e8ShiftPoly 0) e8FamilyIndex 3 4 t],
      ![kCen (e8ShiftPoly 1) e8FamilyIndex t,
        kInt (e8ShiftPoly 1) e8FamilyIndex 2 3 t,
        kInt (e8ShiftPoly 1) e8FamilyIndex 3 4 t],
      ![kCen (e8ShiftPoly 2) e8FamilyIndex t,
        kInt (e8ShiftPoly 2) e8FamilyIndex 2 3 t,
        kInt (e8ShiftPoly 2) e8FamilyIndex 3 4 t]]

/-- Every member of the eighth-factor family has a positive determinant;
no neighboring index or separation of remainder rates is needed. -/
theorem e8FamilyMatrix_det_pos (t : ℕ) : 0 < (e8FamilyMatrix t).det := by
  obtain ⟨h0, h1, h2⟩ := e8ShiftPoly_central_signs t
  have hc := e8Density_continuousOn t
  have hp := e8Density_pos_midpoints t
  have hc0 : 0 < kCen (e8ShiftPoly 0) e8FamilyIndex t := by
    unfold kCen
    exact_mod_cast h0
  have hc1 : kCen (e8ShiftPoly 1) e8FamilyIndex t ≤ 0 := by
    unfold kCen
    exact_mod_cast h1.le
  have hc2 : 0 ≤ kCen (e8ShiftPoly 2) e8FamilyIndex t := by
    unfold kCen
    exact_mod_cast h2.le
  have hd := moment_det_positive (e8Density t) (e8Density t)
    (hc.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩))
    (hc.mono (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩))
    (fun x hx => e8Density_nonneg t (by linarith [hx.1]))
    (fun x hx => e8Density_nonneg t (by linarith [hx.1]))
    ⟨5/2, by norm_num, hp.1⟩ ⟨7/2, by norm_num, hp.2⟩
    (kCen (e8ShiftPoly 0) e8FamilyIndex t)
    (kCen (e8ShiftPoly 1) e8FamilyIndex t)
    (kCen (e8ShiftPoly 2) e8FamilyIndex t)
    hc0 hc1 hc2
  simpa only [e8FamilyMatrix, e8ShiftPoly_moment, pow_zero, one_mul, pow_one] using hd

/-- The common integer logarithmic coefficient of row `i`. -/
noncomputable def e8FormB (t : ℕ) (i : Fin 3) : ℤ :=
  (Nat.lcmUpto (e8FamilyIndex t) : ℤ) *
    (e8ShiftPoly i t).coeff (e8FamilyIndex t)

theorem e8FormB_cast (t : ℕ) (i : Fin 3) :
    (e8FormB t i : ℝ) = (Nat.lcmUpto (e8FamilyIndex t) : ℝ) *
      kCen (e8ShiftPoly i) e8FamilyIndex t := by
  simp only [e8FormB, kCen, Int.cast_mul, Int.cast_natCast]

/-- Integer numerators obtained from the proved content of each shifted row. -/
theorem e8Family_forms (t : ℕ) (i : Fin 3) :
    ∃ A₁ A₂ : ℤ,
      (Nat.lcmUpto (e8FamilyIndex t) : ℝ) *
          kInt (e8ShiftPoly i) e8FamilyIndex 2 3 t =
        (A₁ : ℝ) + e8FormB t i * Real.log (3 / 2) ∧
      (Nat.lcmUpto (e8FamilyIndex t) : ℝ) *
          kInt (e8ShiftPoly i) e8FamilyIndex 3 4 t =
        (A₂ : ℝ) + e8FormB t i * Real.log (4 / 3) :=
  e8ShiftPoly_forms i (by omega) t

/-- At each index, at least one row has a nonzero elimination integer.
This is precisely the nonvanishing hypothesis of `measure_of_form_family`. -/
theorem e8Family_nonvanishing (t : ℕ) (A₁ A₂ : Fin 3 → ℤ)
    (hA₁ : ∀ i : Fin 3, (Nat.lcmUpto (e8FamilyIndex t) : ℝ) *
        kInt (e8ShiftPoly i) e8FamilyIndex 2 3 t =
      (A₁ i : ℝ) + e8FormB t i * Real.log (3 / 2))
    (hA₂ : ∀ i : Fin 3, (Nat.lcmUpto (e8FamilyIndex t) : ℝ) *
        kInt (e8ShiftPoly i) e8FamilyIndex 3 4 t =
      (A₂ i : ℝ) + e8FormB t i * Real.log (4 / 3))
    (p q r : ℤ) (hpqr : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    ∃ i : Fin 3, p * e8FormB t i - q * A₁ i - r * A₂ i ≠ 0 := by
  by_contra hn
  push_neg at hn
  let Λ : ℝ := p + q * Real.log (3 / 2) + r * Real.log (4 / 3)
  have hrow (i : Fin 3) :
      kCen (e8ShiftPoly i) e8FamilyIndex t * Λ -
        q * kInt (e8ShiftPoly i) e8FamilyIndex 2 3 t -
        r * kInt (e8ShiftPoly i) e8FamilyIndex 3 4 t = 0 := by
    have hLpos : (0 : ℝ) < Nat.lcmUpto (e8FamilyIndex t) := by
      exact_mod_cast Nat.lcmUpto_pos _
    have hR : ((p * e8FormB t i - q * A₁ i - r * A₂ i : ℤ) : ℝ) = 0 := by
      rw [hn i]; simp
    push_cast at hR
    have he : (Nat.lcmUpto (e8FamilyIndex t) : ℝ) *
        (kCen (e8ShiftPoly i) e8FamilyIndex t * Λ -
          q * kInt (e8ShiftPoly i) e8FamilyIndex 2 3 t -
          r * kInt (e8ShiftPoly i) e8FamilyIndex 3 4 t) = 0 := by
      dsimp only [Λ]
      linear_combination hR - (q : ℝ) * hA₁ i - (r : ℝ) * hA₂ i -
        ((p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)) * e8FormB_cast t i
    exact (mul_eq_zero.mp he).resolve_left hLpos.ne'
  let v : Fin 3 → ℝ := ![Λ, -(q : ℝ), -(r : ℝ)]
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  norm_num only [Fin.val_zero, Fin.val_one] at r0 r1 r2
  rw [show (2 : Fin 3).val = 2 from rfl] at r2
  have hmul : (e8FamilyMatrix t).mulVec v = 0 := by
    funext i
    fin_cases i
    all_goals simp [e8FamilyMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v]
    · linear_combination r0
    · linear_combination r1
    · linear_combination r2
  have hv := Matrix.eq_zero_of_mulVec_eq_zero (e8FamilyMatrix_det_pos t).ne' hmul
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp [v] at h0 h1 h2
  have hq : q = 0 := by exact_mod_cast h1
  have hr : r = 0 := by exact_mod_cast h2
  have hp : p = 0 := by simpa [Λ, hq, hr] using h0
  exact hpqr.elim (fun h => h hp) (fun h => h.elim (fun h => h hq) (fun h => h hr))

end CollatzMoonshot.FrontA.TwoLog
