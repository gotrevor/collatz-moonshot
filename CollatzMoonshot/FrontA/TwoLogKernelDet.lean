/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernel

/-!
# Non-degeneracy of a kernel from per-step envelope facts (generic)

The Rhin-lite determinant argument (`rhinLite_integralMatrix_det_ne_zero`) uses only six
per-step facts about the central coefficients `c_t` and the integrals `I₁(t)`, `I₂(t)`:
positivity, a factor-16 decay of both integrals, a factor-16 growth of `c_t`, and the ratio gap
`2·I₁(t)·I₂(t+1) ≤ I₁(t+1)·I₂(t)` (`I₁` decays strictly slower than `I₂`).  This module states the
argument for an arbitrary kernel (`kernel_det_ne_zero`), reusing the pure-arithmetic
`det_dominance_of_step_bounds`.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

/-- Cofactor expansion of `kMatrix` along the central-coefficient column. -/
theorem kMatrix_det_cofactor (P : ℕ → ℤ[X]) (N : ℕ → ℕ) (t₀ : ℕ) :
    (kMatrix P N t₀).det
      = kCen P N t₀ * (kInt P N 2 3 (t₀ + 1) * kInt P N 3 4 (t₀ + 2)
            - kInt P N 3 4 (t₀ + 1) * kInt P N 2 3 (t₀ + 2))
        - kCen P N (t₀ + 1) * (kInt P N 2 3 t₀ * kInt P N 3 4 (t₀ + 2)
            - kInt P N 3 4 t₀ * kInt P N 2 3 (t₀ + 2))
        + kCen P N (t₀ + 2) * (kInt P N 2 3 t₀ * kInt P N 3 4 (t₀ + 1)
            - kInt P N 3 4 t₀ * kInt P N 2 3 (t₀ + 1)) := by
  rw [kMatrix, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- **Generic non-degeneracy.**  Positivity, factor-16 decay of `I₁, I₂`, factor-16 growth of
`c`, and the ratio gap give `det ≠ 0` for every window. -/
theorem kernel_det_ne_zero (P : ℕ → ℤ[X]) (N : ℕ → ℕ)
    (hc : ∀ t, 0 < kCen P N t) (hp : ∀ t, 0 < kInt P N 2 3 t) (hq : ∀ t, 0 < kInt P N 3 4 t)
    (hpd : ∀ t, 16 * kInt P N 2 3 (t + 1) ≤ kInt P N 2 3 t)
    (hqd : ∀ t, 16 * kInt P N 3 4 (t + 1) ≤ kInt P N 3 4 t)
    (hcg : ∀ t, 16 * kCen P N t ≤ kCen P N (t + 1))
    (hgap : ∀ t, 2 * (kInt P N 2 3 t * kInt P N 3 4 (t + 1))
      ≤ kInt P N 2 3 (t + 1) * kInt P N 3 4 t) (t₀ : ℕ) :
    (kMatrix P N t₀).det ≠ 0 := by
  rw [kMatrix_det_cofactor]
  set c0 := kCen P N t₀
  set c1 := kCen P N (t₀ + 1)
  set c2 := kCen P N (t₀ + 2)
  set p0 := kInt P N 2 3 t₀
  set p1 := kInt P N 2 3 (t₀ + 1)
  set p2 := kInt P N 2 3 (t₀ + 2)
  set q0 := kInt P N 3 4 t₀
  set q1 := kInt P N 3 4 (t₀ + 1)
  set q2 := kInt P N 3 4 (t₀ + 2)
  have hq1q0 : q1 ≤ q0 := by have := hqd t₀; have := hq (t₀ + 1); linarith
  have hq2q1 : q2 ≤ q1 := by have := hqd (t₀ + 1); have := hq (t₀ + 2); linarith
  have hp2s : 16 * p2 ≤ p1 := hpd (t₀ + 1)
  have hc12 : 16 * c1 ≤ c2 := hcg (t₀ + 1)
  have hc02 : 16 * c0 ≤ c2 := by
    have h1 := hcg t₀; have h2 := hcg (t₀ + 1); have := hc t₀; have := hc (t₀ + 1); nlinarith
  have hmain := det_dominance_of_step_bounds (hc t₀) (hc (t₀ + 1)) (hc (t₀ + 2))
    (hp t₀) (hp (t₀ + 1)) (hp (t₀ + 2)) (hq t₀) (hq (t₀ + 1)) (hq (t₀ + 2))
    (hgap t₀) hq2q1 hq1q0 hp2s hc02 hc12
  -- `det = b − d + a` with `a = −c₂(p₁q₀ − p₀q₁)`; dominance kills it
  intro h
  have htri1 : |c0 * (p1 * q2 - q1 * p2)| ≥ -(c0 * (p1 * q2 - q1 * p2)) := neg_le_abs _
  have htri1' : |c0 * (p1 * q2 - q1 * p2)| ≥ c0 * (p1 * q2 - q1 * p2) := le_abs_self _
  have htri2 : |c1 * (p0 * q2 - q0 * p2)| ≥ -(c1 * (p0 * q2 - q0 * p2)) := neg_le_abs _
  have htri2' : |c1 * (p0 * q2 - q0 * p2)| ≥ c1 * (p0 * q2 - q0 * p2) := le_abs_self _
  linarith [htri1, htri1', htri2, htri2', hmain]

end CollatzMoonshot.FrontA.TwoLog
