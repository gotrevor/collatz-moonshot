/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogEffective

/-!
# Any Rhin-type kernel gives an explicit measure (generic pipeline)

`RhinLiteSep` / `TwoLogEffective` run the Rhin–Wu argument for one specific polynomial family.
Nothing in the transference depends on the family beyond five facts, which this module isolates
for an arbitrary integer polynomial sequence `P t` at index `N = s·t`:

1. **degree** `N ≤ deg P_t ≤ 2N`;
2. **content** `12^(N−j) ∣ [x^j] P_t` (so `x ∈ {2,3,4}` clear and only `lcmUpto N` remains);
3. **remainders** `|∫_2^3 P_t/x^(N+1)|, |∫_3^4 P_t/x^(N+1)| ≤ C·a^N`;
4. **central coefficient** `|[x^N] P_t| ≤ C·b^N`;
5. **non-degeneracy** the real `3×3` matrix `(c_t, I₁(t), I₂(t))` at `t₀, t₀+1, t₀+2` is
   nonsingular.

`kernel_measure` turns these, plus any explicit `lcmUpto N ≤ C₁·γ^N`, into the all-`H` measure
with exponent `log(γb)/log(1/(γa))` and an explicit constant.  This is the shape every new kernel
has to fill; `TwoLogKernelSeven.lean` states the leaves for the kernel found by an LP
search.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

/-- `∫_a^b P_t(x)/x^(N+1) dx` for an integer polynomial sequence. -/
noncomputable def kInt (P : ℕ → ℤ[X]) (N : ℕ → ℕ) (a b : ℝ) (t : ℕ) : ℝ :=
  ∫ x in a..b, ((P t).map (Int.castRingHom ℝ)).eval x / x ^ (N t + 1)

/-- The central coefficient `[x^N] P_t`, as a real. -/
noncomputable def kCen (P : ℕ → ℤ[X]) (N : ℕ → ℕ) (t : ℕ) : ℝ :=
  ((P t).coeff (N t) : ℝ)

/-- The real `3×3` matrix of consecutive `(c_t, I₁(t), I₂(t))`. -/
noncomputable def kMatrix (P : ℕ → ℤ[X]) (N : ℕ → ℕ) (t₀ : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![kCen P N t₀, kInt P N 2 3 t₀, kInt P N 3 4 t₀],
    ![kCen P N (t₀ + 1), kInt P N 2 3 (t₀ + 1), kInt P N 3 4 (t₀ + 1)],
    ![kCen P N (t₀ + 2), kInt P N 2 3 (t₀ + 2), kInt P N 3 4 (t₀ + 2)]]

/-- **The integer forms of a kernel.**  Degree and content give, at every `t`, integers
`A₁, A₂` with `lcmUpto N·I₁ = A₁ + B·log(3/2)`, `lcmUpto N·I₂ = A₂ + B·log(4/3)`,
`B = lcmUpto N·[x^N]P_t`. -/
theorem kernel_forms (P : ℕ → ℤ[X]) (N : ℕ → ℕ)
    (hdeg : ∀ t, ((P t).map (Int.castRingHom ℝ)).natDegree ≤ 2 * N t)
    (hN : ∀ t, N t ≤ ((P t).map (Int.castRingHom ℝ)).natDegree)
    (hcontent : ∀ t j, (12 : ℤ) ^ (N t - j) ∣ (P t).coeff j) (t : ℕ) :
    ∃ A₁ A₂ : ℤ,
      (Nat.lcmUpto (N t) : ℝ) * kInt P N 2 3 t
        = (A₁ : ℝ) + ((Nat.lcmUpto (N t) * (P t).coeff (N t) : ℤ) : ℝ) * Real.log (3 / 2) ∧
      (Nat.lcmUpto (N t) : ℝ) * kInt P N 3 4 t
        = (A₂ : ℝ) + ((Nat.lcmUpto (N t) * (P t).coeff (N t) : ℤ) : ℝ) * Real.log (4 / 3) := by
  obtain ⟨A₁, h₁⟩ := lcm_cleared_log_form_K1 (P t) (ea := 2) (eb := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (N t) (hdeg t) (hN t) (hcontent t)
  obtain ⟨A₂, h₂⟩ := lcm_cleared_log_form_K1 (P t) (ea := 3) (eb := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (N t) (hdeg t) (hN t) (hcontent t)
  refine ⟨A₁, A₂, ?_, ?_⟩
  · simpa [kInt] using h₁
  · simpa [kInt] using h₂

set_option maxHeartbeats 1000000 in
/-- **Generic kernel → explicit measure.**  For an integer polynomial sequence `P t` at index
`N t = s·t` (`s ≥ 1`) with the five kernel facts and an explicit denominator bound
`lcmUpto N ≤ C₁·γ^N`, every `μ` with `log(γb) ≤ μ·log(1/(γa))` is an all-`H` measure:

`|p + q·log(3/2) + r·log(4/3)| ≥ (1/(2C₀·((γb)^s)^3·(6C₀)^μ)) / H^μ`,  `C₀ = C₁·C₂`. -/
theorem kernel_measure (P : ℕ → ℤ[X]) (s : ℕ) (hs : 1 ≤ s)
    (hdeg : ∀ t, ((P t).map (Int.castRingHom ℝ)).natDegree ≤ 2 * (s * t))
    (hN : ∀ t, s * t ≤ ((P t).map (Int.castRingHom ℝ)).natDegree)
    (hcontent : ∀ t j, (12 : ℤ) ^ (s * t - j) ∣ (P t).coeff j)
    (C₁ C₂ γ a b μ : ℝ) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (ha : 0 < a) (hγa : γ * a < 1)
    (hγb : 1 ≤ γ * b) (hγ : 0 < γ)
    (hrem₁ : ∀ t, |kInt P (fun t => s * t) 2 3 t| ≤ C₂ * a ^ (s * t))
    (hrem₂ : ∀ t, |kInt P (fun t => s * t) 3 4 t| ≤ C₂ * a ^ (s * t))
    (hcen : ∀ t, |kCen P (fun t => s * t) t| ≤ C₂ * b ^ (s * t))
    (hdet : ∀ t₀, (kMatrix P (fun t => s * t) t₀).det ≠ 0)
    (hlcm : ∀ t, (Nat.lcmUpto (s * t) : ℝ) ≤ C₁ * γ ^ (s * t))
    (hμ : Real.log (γ * b) ≤ μ * Real.log (1 / (γ * a)))
    (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    1 / (2 * (C₁ * C₂) * ((γ * b) ^ s) ^ (2 + 1) * (6 * (C₁ * C₂)) ^ μ)
        / (max |(p : ℝ)| (max |(q : ℝ)| |(r : ℝ)|)) ^ μ
      ≤ |(p : ℝ) + q * Real.log (3 / 2) + r * Real.log (4 / 3)| := by
  classical
  set N : ℕ → ℕ := fun t => s * t with hNdef
  have hforms := kernel_forms P N hdeg hN hcontent
  choose A₁ A₂ hA₁ hA₂ using hforms
  set B : ℕ → ℤ := fun t => (Nat.lcmUpto (N t) : ℤ) * (P t).coeff (N t) with hBdef
  have hγa0 : 0 < γ * a := mul_pos hγ ha
  have hα0 : 0 < (γ * a) ^ s := pow_pos hγa0 _
  have hα1 : (γ * a) ^ s < 1 := pow_lt_one₀ hγa0.le hγa (by omega)
  have hβ : 1 ≤ (γ * b) ^ s := one_le_pow₀ hγb
  have hL0 : ∀ t, (0 : ℝ) ≤ (Nat.lcmUpto (N t) : ℝ) := fun t => by positivity
  -- the remainder of each form is `lcmUpto N · I_i`
  have hform₁ : ∀ t, (A₁ t : ℝ) + B t * Real.log (3 / 2)
      = (Nat.lcmUpto (N t) : ℝ) * kInt P N 2 3 t := fun t => by rw [hA₁ t]
  have hform₂ : ∀ t, (A₂ t : ℝ) + B t * Real.log (4 / 3)
      = (Nat.lcmUpto (N t) : ℝ) * kInt P N 3 4 t := fun t => by rw [hA₂ t]
  have hrem : ∀ t (I : ℝ), |I| ≤ C₂ * a ^ (s * t) →
      |(Nat.lcmUpto (N t) : ℝ) * I| ≤ C₁ * C₂ * ((γ * a) ^ s) ^ t := by
    intro t I hI
    rw [abs_mul, abs_of_nonneg (hL0 t)]
    calc (Nat.lcmUpto (N t) : ℝ) * |I| ≤ (C₁ * γ ^ (s * t)) * (C₂ * a ^ (s * t)) :=
          mul_le_mul (hlcm t) hI (abs_nonneg _) (by positivity)
      _ = C₁ * C₂ * ((γ * a) ^ s) ^ t := by rw [← pow_mul, mul_pow]; ring
  refine measure_of_form_sequence (Real.log (3 / 2)) (Real.log (4 / 3)) A₁ A₂ B (C₁ * C₂)
    ((γ * a) ^ s) ((γ * b) ^ s) μ 2 (by nlinarith) hα0 hα1 hβ ?_ ?_ ?_ ?_ ?_ p q r h
  · -- exponent
    have hinv : ((γ * a) ^ s)⁻¹ = (1 / (γ * a)) ^ s := by rw [one_div, inv_pow]
    rw [hinv, Real.log_pow, Real.log_pow]
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith [hμ]
  · intro t; rw [hform₁ t]; exact hrem t _ (hrem₁ t)
  · intro t; rw [hform₂ t]; exact hrem t _ (hrem₂ t)
  · intro t
    have : (B t : ℝ) = (Nat.lcmUpto (N t) : ℝ) * kCen P N t := by
      simp [hBdef, kCen]
    rw [this, abs_mul, abs_of_nonneg (hL0 t)]
    calc (Nat.lcmUpto (N t) : ℝ) * |kCen P N t| ≤ (C₁ * γ ^ (s * t)) * (C₂ * b ^ (s * t)) :=
          mul_le_mul (hlcm t) (hcen t) (abs_nonneg _) (by positivity)
      _ = C₁ * C₂ * ((γ * b) ^ s) ^ t := by rw [← pow_mul, mul_pow]; ring
  · -- non-vanishing from the real determinant
    intro p' q' r' h' t₀
    by_contra hcon
    push_neg at hcon
    set Λ : ℝ := (p' : ℝ) + q' * Real.log (3 / 2) + r' * Real.log (4 / 3) with hΛ
    -- each vanishing row gives `c_t Λ − q' I₁ − r' I₂ = 0`
    have hrow : ∀ t, p' * B t - q' * A₁ t - r' * A₂ t = 0 →
        kCen P N t * Λ - q' * kInt P N 2 3 t - r' * kInt P N 3 4 t = 0 := by
      intro t ht
      have hLpos : (0 : ℝ) < (Nat.lcmUpto (N t) : ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
      have hR : ((p' * B t - q' * A₁ t - r' * A₂ t : ℤ) : ℝ) = 0 := by rw [ht]; simp
      have e1 := hform₁ t
      have e2 := hform₂ t
      have eB : (B t : ℝ) = (Nat.lcmUpto (N t) : ℝ) * kCen P N t := by simp [hBdef, kCen]
      push_cast at hR
      have : (Nat.lcmUpto (N t) : ℝ) *
          (kCen P N t * Λ - q' * kInt P N 2 3 t - r' * kInt P N 3 4 t) = 0 := by
        rw [hΛ]; linear_combination hR + (q' : ℝ) * e1 + (r' : ℝ) * e2
          - ((p' : ℝ) + q' * Real.log (3 / 2) + r' * Real.log (4 / 3)) * eB
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hLpos.ne'
      · exact h0
    have r0 := hrow t₀ (hcon t₀ le_rfl (by omega))
    have r1 := hrow (t₀ + 1) (hcon (t₀ + 1) (by omega) (by omega))
    have r2 := hrow (t₀ + 2) (hcon (t₀ + 2) (by omega) (by omega))
    set v : Fin 3 → ℝ := ![Λ, -(q' : ℝ), -(r' : ℝ)] with hv
    have hmul : Matrix.mulVec (kMatrix P N t₀) v = 0 := by
      funext i
      fin_cases i
      · simp [kMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv]
        linear_combination r0
      · simp [kMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv]
        linear_combination r1
      · simp [kMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv]
        linear_combination r2
    have hv0 := Matrix.eq_zero_of_mulVec_eq_zero (hdet t₀) hmul
    have e0 := congrFun hv0 0
    have e1 := congrFun hv0 1
    have e2 := congrFun hv0 2
    simp [hv] at e0 e1 e2
    have hq : q' = 0 := by exact_mod_cast e1
    have hr : r' = 0 := by exact_mod_cast e2
    have hp : p' = 0 := by
      rw [hΛ, hq, hr] at e0; simpa using e0
    rcases h' with h' | h' | h'
    · exact h' hp
    · exact h' hq
    · exact h' hr

end CollatzMoonshot.FrontA.TwoLog
