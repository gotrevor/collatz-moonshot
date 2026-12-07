/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The finite range `2 ≤ H ≤ 10^178` of an all-height measure, by lattice reduction

`RhinImprovementRS` asks for `|a + b·log 2 + d·log 3| ≥ H^(−10)` for **every** height `H ≥ 2`.
The weight-`20` kernel gives it for `H ≥ 10^174` (`TwoLogTwentyMeasure`).  This module proves
the finite range `2 ≤ H ≤ 10^178` unconditionally, by de Weger's reduction, in both height
conventions: `H = max(|a|,|b|,|d|)` (`log23_finite_range`) and Rhin's `H' = max(|b|,|d|)`
(`log23_finite_range_rhin`; Rhin 1987's Proposition uses this one):

* **certified logarithms** (`log_two_mem`, `log_three_mem`): rational brackets of width `~10^(−570)`
  from `u = log(9/8)`, `v = log(256/243)` (mathlib's `Real.abs_log_sub_add_sum_range_le`, 600 and
  450 terms) and `log 2 = 5u + 2v`, `log 3 = 8u + 3v`;
* **lattice bound** (`LatCert.minval_le`): for the lattice of `(b, d, c₂b + c₃d + Ca)`,
  `c_p = ⌊C·log p⌉`, an integer basis change `U` (with inverse `V`) and the exact `LDLᵀ`
  (Gram–Schmidt) decomposition of the reduced Gram matrix give `b² + d² + z² ≥ min dₖ` for every
  nonzero `(a, b, d)`;
* **one reduction step** (`LatCert.step_cover`): with `|C·log p − c_p| ≤ 1/2`,
  `|a + b log 2 + d log 3| ≥ 10^(−f)` whenever `|b|, |d| ≤ X`, provided
  `(C·10^(−f) + X)² ≤ min dₖ − 2X²` (checked exactly);
* four steps `10^178 → 10^36 → 10^8 → 10^2 → 10` (exact LLL over the rationals,
  computed offline) and a brute force over `|a|, |b|, |d| ≤ 10`.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Finset

/-! ### Certified logarithms -/

/-- `Σ_{i<n} x^(i+1)/(i+1)`. -/
def logSer (x : ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, x ^ (i + 1) / (i + 1)

/-- The tail bound `x^(n+1)/(1−x)`. -/
def logErr (x : ℚ) (n : ℕ) : ℚ := x ^ (n + 1) / (1 - x)

theorem neg_log_one_sub_mem (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ((logSer x n : ℚ) : ℝ) - (logErr x n : ℚ) ≤ -Real.log (1 - (x : ℝ)) ∧
      -Real.log (1 - (x : ℝ)) ≤ ((logSer x n : ℚ) : ℝ) + (logErr x n : ℚ) := by
  have hxR0 : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hxR1 : (x : ℝ) < 1 := by exact_mod_cast hx1
  have habs : |(x : ℝ)| = x := abs_of_nonneg hxR0
  have h := Real.abs_log_sub_add_sum_range_le (x := (x : ℝ)) (by rw [habs]; exact hxR1) n
  rw [habs, abs_le] at h
  have hS : ((logSer x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ (i + 1) / (i + 1) := by
    unfold logSer; push_cast; rfl
  have hE : ((logErr x n : ℚ) : ℝ) = (x : ℝ) ^ (n + 1) / (1 - x) := by
    unfold logErr; push_cast; rfl
  rw [hS, hE]
  constructor <;> linarith [h.1, h.2]

def uLo : ℚ := logSer (1 / 9) 600 - logErr (1 / 9) 600
def uHi : ℚ := logSer (1 / 9) 600 + logErr (1 / 9) 600
def vLo : ℚ := logSer (13 / 256) 450 - logErr (13 / 256) 450
def vHi : ℚ := logSer (13 / 256) 450 + logErr (13 / 256) 450

/-- Lower bracket of `log 2`. -/
def L2lo : ℚ := 5 * uLo + 2 * vLo
/-- Upper bracket of `log 2`. -/
def L2hi : ℚ := 5 * uHi + 2 * vHi
/-- Lower bracket of `log 3`. -/
def L3lo : ℚ := 8 * uLo + 3 * vLo
/-- Upper bracket of `log 3`. -/
def L3hi : ℚ := 8 * uHi + 3 * vHi

theorem log_u_eq : -Real.log (1 - ((1 / 9 : ℚ) : ℝ)) = 2 * Real.log 3 - 3 * Real.log 2 := by
  have e : (1 : ℝ) - ((1 / 9 : ℚ) : ℝ) = 2 ^ 3 / 3 ^ 2 := by norm_num
  rw [e, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast; ring

theorem log_v_eq : -Real.log (1 - ((13 / 256 : ℚ) : ℝ)) = 8 * Real.log 2 - 5 * Real.log 3 := by
  have e : (1 : ℝ) - ((13 / 256 : ℚ) : ℝ) = 3 ^ 5 / 2 ^ 8 := by norm_num
  rw [e, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast; ring

theorem u_mem : (uLo : ℝ) ≤ 2 * Real.log 3 - 3 * Real.log 2 ∧
    2 * Real.log 3 - 3 * Real.log 2 ≤ (uHi : ℝ) := by
  have h := neg_log_one_sub_mem (1 / 9) (by norm_num) (by norm_num) 600
  rw [log_u_eq] at h
  unfold uLo uHi; push_cast
  exact h

theorem v_mem : (vLo : ℝ) ≤ 8 * Real.log 2 - 5 * Real.log 3 ∧
    8 * Real.log 2 - 5 * Real.log 3 ≤ (vHi : ℝ) := by
  have h := neg_log_one_sub_mem (13 / 256) (by norm_num) (by norm_num) 450
  rw [log_v_eq] at h
  unfold vLo vHi; push_cast
  exact h

/-- **`log 2` to about 570 digits.** -/
theorem log_two_mem : (L2lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (L2hi : ℝ) := by
  obtain ⟨hu1, hu2⟩ := u_mem
  obtain ⟨hv1, hv2⟩ := v_mem
  unfold L2lo L2hi; push_cast
  constructor <;> linarith

/-- **`log 3` to about 570 digits.** -/
theorem log_three_mem : (L3lo : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (L3hi : ℝ) := by
  obtain ⟨hu1, hu2⟩ := u_mem
  obtain ⟨hv1, hv2⟩ := v_mem
  unfold L3lo L3hi; push_cast
  constructor <;> linarith

/-! ### The quadratic-form bound -/

/-- `LDLᵀ` identity for a `3×3` symmetric form, with the pivots as hypotheses. -/
theorem ldl3 (g00 g01 g02 g11 g12 g22 p r s d2 y0 y1 y2 : ℚ) (hp : g00 * p = g01)
    (hr : g00 * r = g02) (hd2 : d2 = g11 - g00 * p ^ 2) (hs : d2 * s = g12 - g00 * p * r) :
    g00 * y0 ^ 2 + g11 * y1 ^ 2 + g22 * y2 ^ 2 + 2 * g01 * y0 * y1 + 2 * g02 * y0 * y2
        + 2 * g12 * y1 * y2
      = g00 * (y0 + p * y1 + r * y2) ^ 2 + d2 * (y1 + s * y2) ^ 2
        + (g22 - g00 * r ^ 2 - d2 * s ^ 2) * y2 ^ 2 := by
  linear_combination (-2 * y0 * y1) * hp + (-2 * y0 * y2) * hr + (-y1 ^ 2) * hd2
    + (-2 * y1 * y2) * hs

/-- A positive-definite diagonal form is at least its least pivot on nonzero integer points. -/
theorem min_le_ldl (d1 d2 d3 p r s : ℚ) (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < d3)
    (y0 y1 y2 : ℤ) (hy : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0) :
    min d1 (min d2 d3) ≤ d1 * (y0 + p * y1 + r * y2) ^ 2 + d2 * (y1 + s * y2) ^ 2 + d3 * y2 ^ 2 := by
  have hA : 0 ≤ d1 * ((y0 : ℚ) + p * y1 + r * y2) ^ 2 := by positivity
  have hB : 0 ≤ d2 * ((y1 : ℚ) + s * y2) ^ 2 := by positivity
  have hm1 : min d1 (min d2 d3) ≤ d1 := min_le_left _ _
  have hm2 : min d1 (min d2 d3) ≤ d2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : min d1 (min d2 d3) ≤ d3 := (min_le_right _ _).trans (min_le_right _ _)
  by_cases hy2 : y2 = 0
  · subst hy2
    by_cases hy1 : y1 = 0
    · subst hy1
      have hy0 : y0 ≠ 0 := by rcases hy with h | h | h <;> simp_all
      have : (1 : ℚ) ≤ (y0 : ℚ) ^ 2 := by
        have : (1 : ℤ) ≤ y0 ^ 2 := by nlinarith [Int.one_le_abs hy0, sq_abs y0]
        exact_mod_cast this
      push_cast; simp only [mul_zero, add_zero, zero_pow two_ne_zero]
      nlinarith
    · have : (1 : ℚ) ≤ (y1 : ℚ) ^ 2 := by
        have : (1 : ℤ) ≤ y1 ^ 2 := by nlinarith [Int.one_le_abs hy1, sq_abs y1]
        exact_mod_cast this
      push_cast; simp only [mul_zero, add_zero, zero_pow two_ne_zero]
      nlinarith
  · have : (1 : ℚ) ≤ (y2 : ℚ) ^ 2 := by
      have : (1 : ℤ) ≤ y2 ^ 2 := by nlinarith [Int.one_le_abs hy2, sq_abs y2]
      exact_mod_cast this
    nlinarith

/-! ### One reduction step -/

/-- A reduction step: `C = 10^e`, `|b|, |d| ≤ X`, claimed bound `10^(−f)`, basis change `U`
(rows: reduced vectors in terms of `(1,0,c₂), (0,1,c₃), (0,0,C)`), and `V = (Uᵀ)⁻¹`. -/
structure LatCert where
  e : ℕ
  X : ℕ
  f : ℕ
  U : Fin 3 → Fin 3 → ℤ
  V : Fin 3 → Fin 3 → ℤ

namespace LatCert

def C (L : LatCert) : ℤ := 10 ^ L.e
def c2 (L : LatCert) : ℤ := ⌊(L.C : ℚ) * L2lo + 1 / 2⌋
def c3 (L : LatCert) : ℤ := ⌊(L.C : ℚ) * L3lo + 1 / 2⌋

/-- Reduced row `i`. -/
def R (L : LatCert) (i : Fin 3) : Fin 3 → ℤ :=
  ![L.U i 0, L.U i 1, L.U i 0 * L.c2 + L.U i 1 * L.c3 + L.U i 2 * L.C]

/-- Gram matrix of the reduced rows. -/
def G (L : LatCert) (i j : Fin 3) : ℤ := L.R i 0 * L.R j 0 + L.R i 1 * L.R j 1 + L.R i 2 * L.R j 2

def d1 (L : LatCert) : ℚ := L.G 0 0
def p (L : LatCert) : ℚ := L.G 0 1 / L.d1
def r (L : LatCert) : ℚ := L.G 0 2 / L.d1
def d2 (L : LatCert) : ℚ := L.G 1 1 - L.d1 * L.p ^ 2
def s (L : LatCert) : ℚ := (L.G 1 2 - L.d1 * L.p * L.r) / L.d2
def d3 (L : LatCert) : ℚ := L.G 2 2 - L.d1 * L.r ^ 2 - L.d2 * L.s ^ 2
def minval (L : LatCert) : ℚ := min L.d1 (min L.d2 L.d3)

/-- The exact check of one step. -/
def check (L : LatCert) : Bool :=
  decide (∀ k j : Fin 3,
      L.U 0 k * L.V 0 j + L.U 1 k * L.V 1 j + L.U 2 k * L.V 2 j = if k = j then 1 else 0) &&
    decide (0 < L.d1) && decide (0 < L.d2) && decide (0 < L.d3) &&
    decide ((L.c2 : ℚ) - 1 / 2 ≤ L.C * L2lo) && decide ((L.C : ℚ) * L2hi ≤ L.c2 + 1 / 2) &&
    decide ((L.c3 : ℚ) - 1 / 2 ≤ L.C * L3lo) && decide ((L.C : ℚ) * L3hi ≤ L.c3 + 1 / 2) &&
    decide (((L.C : ℚ) / 10 ^ L.f + L.X) ^ 2 ≤ L.minval - 2 * (L.X : ℚ) ^ 2)

/-- **The lattice bound.**  For every nonzero integer `(a, b, d)`,
`min dₖ ≤ b² + d² + (c₂b + c₃d + Ca)²`. -/
theorem minval_le (L : LatCert) (h : L.check = true) (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    L.minval ≤ ((b ^ 2 + d ^ 2 + (L.c2 * b + L.c3 * d + L.C * a) ^ 2 : ℤ) : ℚ) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hUV, hd1⟩, hd2⟩, hd3⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  -- coordinates `y = V x`, `x = (b, d, a)`
  obtain ⟨y0, hy0⟩ : ∃ y : ℤ, y = L.V 0 0 * b + L.V 0 1 * d + L.V 0 2 * a := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y : ℤ, y = L.V 1 0 * b + L.V 1 1 * d + L.V 1 2 * a := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y : ℤ, y = L.V 2 0 * b + L.V 2 1 * d + L.V 2 2 * a := ⟨_, rfl⟩
  have e00 := hUV 0 0
  have e01 := hUV 0 1
  have e02 := hUV 0 2
  have e10 := hUV 1 0
  have e11 := hUV 1 1
  have e12 := hUV 1 2
  have e20 := hUV 2 0
  have e21 := hUV 2 1
  have e22 := hUV 2 2
  rw [if_pos (rfl : (0 : Fin 3) = 0)] at e00
  rw [if_pos (rfl : (1 : Fin 3) = 1)] at e11
  rw [if_pos (rfl : (2 : Fin 3) = 2)] at e22
  rw [if_neg (show (0 : Fin 3) ≠ 1 by decide)] at e01
  rw [if_neg (show (0 : Fin 3) ≠ 2 by decide)] at e02
  rw [if_neg (show (1 : Fin 3) ≠ 0 by decide)] at e10
  rw [if_neg (show (1 : Fin 3) ≠ 2 by decide)] at e12
  rw [if_neg (show (2 : Fin 3) ≠ 0 by decide)] at e20
  rw [if_neg (show (2 : Fin 3) ≠ 1 by decide)] at e21
  have hb : b = L.U 0 0 * y0 + L.U 1 0 * y1 + L.U 2 0 * y2 := by
    rw [hy0, hy1, hy2]; linear_combination (-b) * e00 - d * e01 - a * e02
  have hd : d = L.U 0 1 * y0 + L.U 1 1 * y1 + L.U 2 1 * y2 := by
    rw [hy0, hy1, hy2]; linear_combination (-b) * e10 - d * e11 - a * e12
  have ha : a = L.U 0 2 * y0 + L.U 1 2 * y1 + L.U 2 2 * y2 := by
    rw [hy0, hy1, hy2]; linear_combination (-b) * e20 - d * e21 - a * e22
  have hy : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨h0, h1, h2⟩ := hc
    have z1 : a = 0 := by rw [ha, h0, h1, h2]; ring
    have z2 : b = 0 := by rw [hb, h0, h1, h2]; ring
    have z3 : d = 0 := by rw [hd, h0, h1, h2]; ring
    rcases hne with h | h | h
    · exact h z1
    · exact h z2
    · exact h z3
  -- the Gram identity over `ℤ`
  have hgram : b ^ 2 + d ^ 2 + (L.c2 * b + L.c3 * d + L.C * a) ^ 2
      = L.G 0 0 * y0 ^ 2 + L.G 1 1 * y1 ^ 2 + L.G 2 2 * y2 ^ 2 + 2 * L.G 0 1 * y0 * y1
        + 2 * L.G 0 2 * y0 * y2 + 2 * L.G 1 2 * y1 * y2 := by
    rw [hb, hd, ha]
    simp only [G, R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hgram]
  push_cast
  have hG0 : (L.G 0 0 : ℚ) ≠ 0 := by
    have : (0 : ℚ) < L.d1 := hd1
    simp only [d1] at this
    exact this.ne'
  have hD2 : L.d2 ≠ 0 := hd2.ne'
  have hp : (L.G 0 0 : ℚ) * L.p = L.G 0 1 := by
    simp only [p, d1]; field_simp
  have hr : (L.G 0 0 : ℚ) * L.r = L.G 0 2 := by
    simp only [r, d1]; field_simp
  have hd2e : L.d2 = (L.G 1 1 : ℚ) - L.G 0 0 * L.p ^ 2 := by simp only [d2, d1]
  have hs : L.d2 * L.s = (L.G 1 2 : ℚ) - L.G 0 0 * L.p * L.r := by
    simp only [s, d1]; field_simp
  rw [ldl3 _ _ _ _ _ _ L.p L.r L.s L.d2 _ _ _ hp hr hd2e hs]
  have key := min_le_ldl L.d1 L.d2 L.d3 L.p L.r L.s hd1 hd2 hd3 y0 y1 y2 hy
  have hd3e : L.d3 = (L.G 2 2 : ℚ) - L.G 0 0 * L.r ^ 2 - L.d2 * L.s ^ 2 := by simp only [d3, d1]
  have hd1e : L.d1 = (L.G 0 0 : ℚ) := rfl
  rw [hd3e, hd1e] at key
  simp only [minval, hd1e, hd3e]
  exact key

/-- **One reduction step.**  If `L.check`, then `|a + b log 2 + d log 3| ≥ 10^(−f)` for every
nonzero integer `(a, b, d)` with `|b|, |d| ≤ X`. -/
theorem lam_ge (L : LatCert) (h : L.check = true) (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hb : |(b : ℝ)| ≤ L.X) (hd : |(d : ℝ)| ≤ L.X) :
    1 / (10 : ℝ) ^ L.f ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have hmin := L.minval_le h a b d hne
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩, hfin⟩ := h
  obtain ⟨l2a, l2b⟩ := log_two_mem
  obtain ⟨l3a, l3b⟩ := log_three_mem
  have hC0 : (0 : ℝ) ≤ (L.C : ℝ) := by unfold C; positivity
  -- `|c₂ − C log 2| ≤ 1/2`, `|c₃ − C log 3| ≤ 1/2`
  have e2a : ((L.c2 : ℚ) : ℝ) - 1 / 2 ≤ (L.C : ℝ) * Real.log 2 := by
    have : (((L.c2 : ℚ) - 1 / 2 : ℚ) : ℝ) ≤ (((L.C : ℚ) * L2lo : ℚ) : ℝ) := by exact_mod_cast h2a
    push_cast at this ⊢; nlinarith
  have e2b : (L.C : ℝ) * Real.log 2 ≤ ((L.c2 : ℚ) : ℝ) + 1 / 2 := by
    have : (((L.C : ℚ) * L2hi : ℚ) : ℝ) ≤ (((L.c2 : ℚ) + 1 / 2 : ℚ) : ℝ) := by exact_mod_cast h2b
    push_cast at this ⊢; nlinarith
  have e3a : ((L.c3 : ℚ) : ℝ) - 1 / 2 ≤ (L.C : ℝ) * Real.log 3 := by
    have : (((L.c3 : ℚ) - 1 / 2 : ℚ) : ℝ) ≤ (((L.C : ℚ) * L3lo : ℚ) : ℝ) := by exact_mod_cast h3a
    push_cast at this ⊢; nlinarith
  have e3b : (L.C : ℝ) * Real.log 3 ≤ ((L.c3 : ℚ) : ℝ) + 1 / 2 := by
    have : (((L.C : ℚ) * L3hi : ℚ) : ℝ) ≤ (((L.c3 : ℚ) + 1 / 2 : ℚ) : ℝ) := by exact_mod_cast h3b
    push_cast at this ⊢; nlinarith
  push_cast at e2a e2b e3a e3b
  set Λ := (a : ℝ) + b * Real.log 2 + d * Real.log 3 with hΛ
  set z : ℝ := (L.c2 : ℝ) * b + (L.c3 : ℝ) * d + (L.C : ℝ) * a with hz
  -- `|z − CΛ| ≤ X`
  have herr : |z - (L.C : ℝ) * Λ| ≤ L.X := by
    have hid : z - (L.C : ℝ) * Λ = b * ((L.c2 : ℝ) - L.C * Real.log 2)
        + d * ((L.c3 : ℝ) - L.C * Real.log 3) := by rw [hz, hΛ]; ring
    rw [hid]
    have h1 : |(b : ℝ) * ((L.c2 : ℝ) - L.C * Real.log 2)| ≤ L.X / 2 := by
      rw [abs_mul]
      have : |(L.c2 : ℝ) - L.C * Real.log 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (b : ℝ), abs_nonneg ((L.c2 : ℝ) - L.C * Real.log 2)]
    have h2 : |(d : ℝ) * ((L.c3 : ℝ) - L.C * Real.log 3)| ≤ L.X / 2 := by
      rw [abs_mul]
      have : |(L.c3 : ℝ) - L.C * Real.log 3| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (d : ℝ), abs_nonneg ((L.c3 : ℝ) - L.C * Real.log 3)]
    calc _ ≤ |(b : ℝ) * ((L.c2 : ℝ) - L.C * Real.log 2)| + |(d : ℝ) * ((L.c3 : ℝ) - L.C * Real.log 3)| :=
          abs_add_le _ _
      _ ≤ L.X / 2 + L.X / 2 := add_le_add h1 h2
      _ = L.X := by ring
  -- the quadratic bound in `ℝ`
  have hminR : ((L.minval : ℚ) : ℝ) ≤ (b : ℝ) ^ 2 + (d : ℝ) ^ 2 + z ^ 2 := by
    have : ((L.minval : ℚ) : ℝ) ≤ (((b ^ 2 + d ^ 2 + (L.c2 * b + L.c3 * d + L.C * a) ^ 2 : ℤ) : ℚ) : ℝ) := by
      exact_mod_cast hmin
    rw [hz]; push_cast at this; linarith
  have hfinR : (((L.C : ℝ) / 10 ^ L.f + L.X)) ^ 2 ≤ ((L.minval : ℚ) : ℝ) - 2 * (L.X : ℝ) ^ 2 := by
    have : ((((L.C : ℚ) / 10 ^ L.f + L.X) ^ 2 : ℚ) : ℝ) ≤ ((L.minval - 2 * (L.X : ℚ) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hfin
    push_cast at this; linarith
  have hb2 : (b : ℝ) ^ 2 ≤ (L.X : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hd2 : (d : ℝ) ^ 2 ≤ (L.X : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  by_contra hcon
  push_neg at hcon
  have hX0 : (0 : ℝ) ≤ L.X := Nat.cast_nonneg _
  have hz1 : |z| ≤ (L.C : ℝ) * |Λ| + L.X := by
    have := abs_sub_abs_le_abs_sub z ((L.C : ℝ) * Λ)
    rw [abs_mul, abs_of_nonneg hC0] at this
    linarith
  have hT : (L.C : ℝ) * |Λ| + L.X ≤ (L.C : ℝ) / 10 ^ L.f + L.X := by
    have := mul_le_mul_of_nonneg_left hcon.le hC0
    rw [mul_one_div] at this; linarith
  have hz2 : z ^ 2 ≤ ((L.C : ℝ) / 10 ^ L.f + L.X) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hz1.trans hT) 2
  -- strictness: `|Λ| < 10^(−f)` with `C > 0`
  have hCpos : (0 : ℝ) < (L.C : ℝ) := by unfold C; positivity
  have hz1' : |z| < (L.C : ℝ) / 10 ^ L.f + L.X := by
    have := mul_lt_mul_of_pos_left hcon hCpos
    rw [mul_one_div] at this; linarith
  have hz2' : z ^ 2 < ((L.C : ℝ) / 10 ^ L.f + L.X) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hz1' (abs_nonneg _) two_ne_zero
  linarith

/-- **One step covers a height range.**  `10^g ≤ H ≤ X` and `f ≤ 10g` give
`H^(−10) ≤ |a + b log 2 + d log 3|`. -/
theorem step_cover (L : LatCert) (h : L.check = true) (g : ℕ) (hg : L.f ≤ 10 * g)
    (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (hlo : (10 : ℝ) ^ g ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|))
    (hhi : max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) ≤ L.X) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(10 : ℝ))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H := max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) with hH
  have hb : |(b : ℝ)| ≤ L.X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hhi
  have hd : |(d : ℝ)| ≤ L.X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hhi
  have hl := L.lam_ge h a b d hne hb hd
  have hgpos : (0 : ℝ) < 10 ^ g := by positivity
  have hHpos : 0 < H := lt_of_lt_of_le hgpos hlo
  rw [Real.rpow_neg hHpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine le_trans ?_ hl
  rw [one_div]
  apply inv_anti₀ (by positivity)
  calc (10 : ℝ) ^ L.f ≤ 10 ^ (10 * g) := pow_le_pow_right₀ (by norm_num) hg
    _ = (10 ^ g) ^ 10 := by rw [← pow_mul, mul_comm]
    _ ≤ H ^ 10 := pow_le_pow_left₀ hgpos.le hlo 10

end LatCert

/-! ### Brute force for `H ≤ 10` -/

/-- Interval lower end of `a + b log 2 + d log 3`. -/
def lamLo (a b d : ℤ) : ℚ :=
  a + (if 0 ≤ b then b * L2lo else b * L2hi) + (if 0 ≤ d then d * L3lo else d * L3hi)

/-- Interval upper end. -/
def lamHi (a b d : ℤ) : ℚ :=
  a + (if 0 ≤ b then b * L2hi else b * L2lo) + (if 0 ≤ d then d * L3hi else d * L3lo)

theorem lam_mem (a b d : ℤ) :
    (lamLo a b d : ℝ) ≤ (a : ℝ) + b * Real.log 2 + d * Real.log 3 ∧
      (a : ℝ) + b * Real.log 2 + d * Real.log 3 ≤ (lamHi a b d : ℝ) := by
  obtain ⟨l2a, l2b⟩ := log_two_mem
  obtain ⟨l3a, l3b⟩ := log_three_mem
  have tb : ∀ (x : ℤ) (lo hi : ℚ) (L : ℝ), (lo : ℝ) ≤ L → L ≤ hi →
      (((if 0 ≤ x then x * lo else x * hi : ℚ)) : ℝ) ≤ x * L ∧
        (x : ℝ) * L ≤ (((if 0 ≤ x then x * hi else x * lo : ℚ)) : ℝ) := by
    intro x lo hi L h1 h2
    split_ifs with hx
    · have : (0 : ℝ) ≤ x := by exact_mod_cast hx
      push_cast; constructor <;> nlinarith
    · have : (x : ℝ) < 0 := by exact_mod_cast (not_le.mp hx)
      push_cast; constructor <;> nlinarith
  obtain ⟨b1, b2⟩ := tb b L2lo L2hi _ l2a l2b
  obtain ⟨d1, d2⟩ := tb d L3lo L3hi _ l3a l3b
  unfold lamLo lamHi
  push_cast at b1 b2 d1 d2 ⊢
  constructor <;> linarith

/-- The check for one small triple. -/
def smallOK (a b d : ℤ) : Bool :=
  let H : ℚ := max |(a : ℚ)| (max |(b : ℚ)| |(d : ℚ)|)
  decide (H < 2) || decide (1 ≤ lamLo a b d * H ^ 10) || decide (lamHi a b d * H ^ 10 ≤ -1)

theorem smallOK_sound (a b d : ℤ) (h : smallOK a b d = true)
    (hH : 2 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(10 : ℝ))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H := max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) with hHdef
  have hHq : ((max |(a : ℚ)| (max |(b : ℚ)| |(d : ℚ)|) : ℚ) : ℝ) = H := by
    rw [hHdef]; push_cast; rfl
  have hHpos : 0 < H := by linarith
  rw [Real.rpow_neg hHpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hH10 : 0 < H ^ 10 := pow_pos hHpos 10
  obtain ⟨m1, m2⟩ := lam_mem a b d
  simp only [smallOK, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · have : (((max |(a : ℚ)| (max |(b : ℚ)| |(d : ℚ)|)) : ℚ) : ℝ) < 2 := by exact_mod_cast h
    rw [hHq] at this; linarith
  · have h' : ((1 : ℚ) : ℝ) ≤ ((lamLo a b d * (max |(a : ℚ)| (max |(b : ℚ)| |(d : ℚ)|)) ^ 10 : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [show ((max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|))) = H from rfl] at h'
    have hlo : (H ^ 10)⁻¹ ≤ (lamLo a b d : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hH10]; linarith
    rw [abs_of_pos (by have := inv_pos.mpr hH10; linarith)]
    linarith
  · have h' : ((lamHi a b d * (max |(a : ℚ)| (max |(b : ℚ)| |(d : ℚ)|)) ^ 10 : ℚ) : ℝ) ≤ ((-1 : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [show ((max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|))) = H from rfl] at h'
    have hhi : (lamHi a b d : ℝ) ≤ -(H ^ 10)⁻¹ := by
      have key : (lamHi a b d : ℝ) ≤ -1 / H ^ 10 := by rw [le_div_iff₀ hH10]; linarith
      rwa [neg_div, one_div] at key
    rw [abs_of_neg (by have := inv_pos.mpr hH10; linarith)]
    linarith

/-- All triples with `|a|, |b|, |d| ≤ 10`. -/
def bruteOK : Bool :=
  (List.range 21).all fun i => (List.range 21).all fun j => (List.range 21).all fun k =>
    smallOK ((i : ℤ) - 10) ((j : ℤ) - 10) ((k : ℤ) - 10)

theorem smallOK_of_brute (h : bruteOK = true) (a b d : ℤ) (ha : |a| ≤ 10) (hb : |b| ≤ 10)
    (hd : |d| ≤ 10) : smallOK a b d = true := by
  simp only [bruteOK, List.all_eq_true, List.mem_range] at h
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hd' := abs_le.mp hd
  have := h (a + 10).toNat (by omega) (b + 10).toNat (by omega) (d + 10).toNat (by omega)
  rwa [show (((a + 10).toNat : ℕ) : ℤ) - 10 = a by omega,
    show (((b + 10).toNat : ℕ) : ℤ) - 10 = b by omega,
    show (((d + 10).toNat : ℕ) : ℤ) - 10 = d by omega] at this

/-! ### The data (generated) -/

/-- Step 1: `|b|,|d| ≤ 10^178`, `C = 10^537`, `λ = 10^(−359)`. -/
def latU1 : Fin 3 → Fin 3 → ℤ :=
  ![![-25497677396252810853722590322643059091109311649737716992961011940263324273899319628965738409886095497633788603687017966060283980109896828324496357155826480554416060457730734983423, 50050268200974804382449020345071062120815696617622622725839193739177763013432503245268636884166016404440639528533783679154877203915804102421034754761593089391323239593540848431728, -37312196498685959645560526220194438571142249880278062451672381861611604898513441457918205001371578524245636679059897593704130424033465064779992607987327388249575307080039890681092],
    ![-67534883737792504506834309268608539958885506967601296389807411492974689688183925484968282843496952064198841995365445173509197497254537523508466494760883717256793375415644557237796, -42318397505712501153253735039098174555697517101947625519814887687418569078737059577363747192935165419984380467183369684292356377419250598764975889581856313347358788045826646468517, 93303125788812210755126133349611447593083653912680728325714723332133805156247134374979055144023379097648516568321219490910976097894875742873144761224444763053079662768541420546586],
    ![81083985952101362666795329610128884284017057694217851685061128453349155023297222793554852092255391579274023036065707892915122924480395562828497079969212316891972360142085166091046, -37091225003289378346909889036816428367037067931027921381641712395852415881458306767072336033551329357969010608818876141795993027302012069642075396345006388908145848162836423092366, -15454260660893713847162761059620459841240056901108616990196054483677719721618456051094165775547823300728964729258561825870585171015171488764675674397880435482471272208863936406697]]

/-- Step 2: `|b|,|d| ≤ 10^36`, `C = 10^111`, `λ = 10^(−75)`. -/
def latU2 : Fin 3 → Fin 3 → ℤ :=
  ![![2763703364719333304496461485656719156, -9677526983776984546907160665499623543, 8716196873135381334231702504216356356],
    ![-4972089995544041011815431028243278736, -5526026967908703751189076489770692191, 9517351296357538839528745882725614581],
    ![-6412321161108090704106083419996625943, -2936078206569983483501294351041995650, 7670293931895356394810025136022104910]]

/-- Step 3: `|b|,|d| ≤ 10^8`, `C = 10^27`, `λ = 10^(−19)`. -/
def latU3 : Fin 3 → Fin 3 → ℤ :=
  ![![-71858665, 3009240, 46502643],
    ![-1299265915, -474971678, 1422392228],
    ![-327162031, 1627001001, -1560671854]]

/-- Step 4: `|b|,|d| ≤ 10^2`, `C = 10^9`, `λ = 10^(−7)`. -/
def latU4 : Fin 3 → Fin 3 → ℤ :=
  ![![-74, -139, 204],
    ![107, -1249, 1298],
    ![1523, 622, -1739]]

def latV1 : Fin 3 → Fin 3 → ℤ :=
  ![![4114726777947640843218059001338620881903929777817745945168597835286710170087789251245870704969213258912408275386748424788924125291341644048559455442474648517195607711561989022358489879411743346570356667816192223147712388143192892728351656939563514934752338914560674667109546816840424783057950626506672312301470770048309930858857003134868175944386293802420825, 6521687643760198350879170311223683313892934873713964521319637900276974883981814918728459691409699318799284443720366182175944725388444015510251706389282224478226187229117888910683889172309160941263820518084176730414813686750597087649020626125469144701966612002706120963388670584282172221291316538839498303431238212052296650556574751610226456030349698364549144, 5936295917158084361091570354220808374255031173879084652896891925134689196669456646293968575965363462025662049280571091023118658285532393463590635543993693103991555529431964657628482900713524878453514596479433685380453561880007227413210680264170934528616771336544731320473312941340962997353811325036989781595128289932070794494068693925958001913770790728864118],
    ![2157444966625211575557128986633423952466328114734459471872405790725414197678900315278132132111921726152600954250854677526483749540552652121139160987910233726824801533373435783528454888993491331781543044791519714717534340336327685704505820606112926904594616509717497868978609016880648511213158170100337032839360501069248998904858343660117886811439352612226088, 3419469369470566675651992890404806032138671331325265201176853174231627812263913959363116592995180066465098371929470515844540569308228870058845524070067670212642916995783383862780582649061692301723804766948739050879042704976297574189512748226118866055712879037387212482206540336772784007959288688358558261819509080130529080457724941373860380418461026703886063, 3112535154341047907729522291351087446793660897063027296874551096453608081447206632164322946765556010942940786991120236045961328017874861132019933260169293131115157325627246533626062748576507137830781726618335859919361074175148388147355288085503105178752739360588167819377613617910080181901354669495463162955715199746296317226747543241406987512109949755258670],
    ![3090854106476693370165150872341153365746912184150479533729287122110830654816665754733030645111829035499165192159996132296294237646108486926551309633124266082863200837628701441839369112255314301226722941421671428995704256165280955437386098075028322832503582700577329937608340607743769317221048589551045356029619901316585092292658291822095514299976914999300044, 4898887853965554660567723374008841686044523460973692929673039954132775344722604045568396685704358312606853823400218934736109241106895616012903566929926654267848206824550878339040910981703396206208126676884952145714742433475281289476925381772087185335565510881775208310905536047526999806108704549759185657145289501052999630620994746197771298554878852954197110, 4459159891525213598884083927111592036714463601326384742734962259897405634253658834883294957344505711896511530146725076197023979026710565138741141141775833737699643571581497639791122045127818300523350280411276885758028917538876054725223275362203419313981541510985107945702151317280280099609672739861181158143121320204960704446701854498524416399141349653585179]]

def latV2 : Fin 3 → Fin 3 → ℤ :=
  ![![-14442563393934275712289907151612386396215983990710243661129992160541185160, -22890921393673898336213486263726622066559929010063414575902682250479481123, -20836214586153456021796647983377704325041649895624895467398261802968612713],
    ![48638040816031947418924379253131232732924611992776731906896847549650044730, 77089470801955659249247627502172455245704858457346942634838562077161199668, 70169860283844281513953855607210514607051516623061594421246810750511047449],
    ![-43938485006037310730253137466157837568484621471804944413307685916769264487, -69640851073067921174115069126251204853427063193767153350404157185028859652, -63389834422384103590674867882251966962167725028489849415736574672226192444]]

def latV3 : Fin 3 → Fin 3 → ℤ :=
  ![![-1572958649468869216, -2493080474593151478, -2269299643112138933],
    ![80356282880076603, 127361695062262843, 115929610815357225],
    ![26367757965331674, 41791907603142275, 38040633655944470]]

def latV4 : Fin 3 → Fin 3 → ℤ :=
  ![![1364655, 2162927, 1968781],
    ![-114833, -182006, -165669],
    ![74374, 117880, 107299]]

def lat1 : LatCert := ⟨537, 10 ^ 178, 359, latU1, latV1⟩
def lat2 : LatCert := ⟨111, 10 ^ 36, 75, latU2, latV2⟩
def lat3 : LatCert := ⟨27, 10 ^ 8, 19, latU3, latV3⟩
def lat4 : LatCert := ⟨9, 10 ^ 2, 7, latU4, latV4⟩

theorem lat1_f : lat1.f = 359 := rfl
theorem lat2_f : lat2.f = 75 := rfl
theorem lat3_f : lat3.f = 19 := rfl
theorem lat4_f : lat4.f = 7 := rfl
theorem lat1_X : lat1.X = 10 ^ 178 := rfl
theorem lat2_X : lat2.X = 10 ^ 36 := rfl
theorem lat3_X : lat3.X = 10 ^ 8 := rfl
theorem lat4_X : lat4.X = 10 ^ 2 := rfl

theorem lat1_ok : lat1.check = true := by native_decide
theorem lat2_ok : lat2.check = true := by native_decide
theorem lat3_ok : lat3.check = true := by native_decide
theorem lat4_ok : lat4.check = true := by native_decide
theorem brute_ok : bruteOK = true := by native_decide

theorem int_abs_le_ten_of {a : ℤ} {H : ℝ} (ha : |(a : ℝ)| ≤ H) (hH : H < 10) : |a| ≤ 10 := by
  have h : ((|a| : ℤ) : ℝ) < 10 := by push_cast; linarith
  have : |a| < 10 := by exact_mod_cast h
  omega

/-- **The finite range, unconditionally:** `|a + b·log 2 + d·log 3| ≥ H^(−10)` for every nonzero
integer `(a, b, d)` with `2 ≤ H ≤ 10^178`. -/
theorem log23_finite_range (a b d : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (h2 : 2 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|))
    (hX : max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) ≤ 10 ^ 178) :
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-(10 : ℝ))
      ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H := max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) with hH
  by_cases s1 : (10 : ℝ) ^ 36 ≤ H
  · exact lat1.step_cover lat1_ok 36 (by rw [lat1_f]; norm_num) a b d hne s1
      (by rw [lat1_X, Nat.cast_pow, Nat.cast_ofNat]; linarith)
  by_cases s2 : (10 : ℝ) ^ 8 ≤ H
  · exact lat2.step_cover lat2_ok 8 (by rw [lat2_f]; norm_num) a b d hne s2
      (by rw [lat2_X, Nat.cast_pow, Nat.cast_ofNat]; linarith)
  by_cases s3 : (10 : ℝ) ^ 2 ≤ H
  · exact lat3.step_cover lat3_ok 2 (by rw [lat3_f]; norm_num) a b d hne s3
      (by rw [lat3_X, Nat.cast_pow, Nat.cast_ofNat]; linarith)
  by_cases s4 : (10 : ℝ) ^ 1 ≤ H
  · exact lat4.step_cover lat4_ok 1 (by rw [lat4_f]; norm_num) a b d hne s4
      (by rw [lat4_X, Nat.cast_pow, Nat.cast_ofNat]; linarith)
  push_neg at s4
  rw [pow_one] at s4
  have ha : |a| ≤ 10 := int_abs_le_ten_of (le_max_left _ _) s4
  have hb : |b| ≤ 10 := int_abs_le_ten_of (le_trans (le_max_left _ _) (le_max_right _ _)) s4
  have hd : |d| ≤ 10 := int_abs_le_ten_of (le_trans (le_max_right _ _) (le_max_right _ _)) s4
  exact smallOK_sound a b d (smallOK_of_brute brute_ok a b d ha hb hd) h2

/-! ### Rhin's height convention `H' = max(|b|, |d|)` -/

/-- One step in Rhin's height: `10^g ≤ max(|b|,|d|) ≤ X` and `f ≤ 10g` give
`max(|b|,|d|)^(−10) ≤ |a + b log 2 + d log 3|`. -/
theorem LatCert.step_cover_rhin (L : LatCert) (h : L.check = true) (g : ℕ) (hg : L.f ≤ 10 * g)
    (a b d : ℤ) (hlo : (10 : ℝ) ^ g ≤ max |(b : ℝ)| |(d : ℝ)|)
    (hhi : max |(b : ℝ)| |(d : ℝ)| ≤ L.X) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(10 : ℝ)) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H := max |(b : ℝ)| |(d : ℝ)| with hH
  have hgpos : (0 : ℝ) < 10 ^ g := by positivity
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨-, hb0, hd0⟩ := hc
    have h0 : H = 0 := by rw [hH, hb0, hd0]; simp
    linarith
  have hb : |(b : ℝ)| ≤ L.X := le_trans (le_max_left _ _) hhi
  have hd : |(d : ℝ)| ≤ L.X := le_trans (le_max_right _ _) hhi
  have hl := L.lam_ge h a b d hne hb hd
  have hHpos : 0 < H := lt_of_lt_of_le hgpos hlo
  rw [Real.rpow_neg hHpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine le_trans ?_ hl
  rw [one_div]
  apply inv_anti₀ (by positivity)
  calc (10 : ℝ) ^ L.f ≤ 10 ^ (10 * g) := pow_le_pow_right₀ (by norm_num) hg
    _ = (10 ^ g) ^ 10 := by rw [← pow_mul, mul_comm]
    _ ≤ H ^ 10 := pow_le_pow_left₀ hgpos.le hlo 10

/-- The check for one small triple, Rhin's height. -/
def smallOKr (a b d : ℤ) : Bool :=
  let H : ℚ := max |(b : ℚ)| |(d : ℚ)|
  decide (H < 2) || decide (1 ≤ lamLo a b d * H ^ 10) || decide (lamHi a b d * H ^ 10 ≤ -1)

theorem smallOKr_sound (a b d : ℤ) (h : smallOKr a b d = true)
    (hH : 2 ≤ max |(b : ℝ)| |(d : ℝ)|) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(10 : ℝ)) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H := max |(b : ℝ)| |(d : ℝ)| with hHdef
  have hHq : ((max |(b : ℚ)| |(d : ℚ)| : ℚ) : ℝ) = H := by
    rw [hHdef]; push_cast; rfl
  have hHpos : 0 < H := by linarith
  rw [Real.rpow_neg hHpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hH10 : 0 < H ^ 10 := pow_pos hHpos 10
  obtain ⟨m1, m2⟩ := lam_mem a b d
  simp only [smallOKr, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · have : (((max |(b : ℚ)| |(d : ℚ)|) : ℚ) : ℝ) < 2 := by exact_mod_cast h
    rw [hHq] at this; linarith
  · have h' : ((1 : ℚ) : ℝ) ≤ ((lamLo a b d * (max |(b : ℚ)| |(d : ℚ)|) ^ 10 : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [show ((max |(b : ℝ)| |(d : ℝ)|)) = H from rfl] at h'
    have hlo : (H ^ 10)⁻¹ ≤ (lamLo a b d : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hH10]; linarith
    rw [abs_of_pos (by have := inv_pos.mpr hH10; linarith)]
    linarith
  · have h' : ((lamHi a b d * (max |(b : ℚ)| |(d : ℚ)|) ^ 10 : ℚ) : ℝ) ≤ ((-1 : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [show ((max |(b : ℝ)| |(d : ℝ)|)) = H from rfl] at h'
    have hhi : (lamHi a b d : ℝ) ≤ -(H ^ 10)⁻¹ := by
      have key : (lamHi a b d : ℝ) ≤ -1 / H ^ 10 := by rw [le_div_iff₀ hH10]; linarith
      rwa [neg_div, one_div] at key
    rw [abs_of_neg (by have := inv_pos.mpr hH10; linarith)]
    linarith

/-- All triples with `|a| ≤ 30`, `|b|, |d| ≤ 10`. -/
def bruteOKr : Bool :=
  (List.range 61).all fun i => (List.range 21).all fun j => (List.range 21).all fun k =>
    smallOKr ((i : ℤ) - 30) ((j : ℤ) - 10) ((k : ℤ) - 10)

theorem smallOKr_of_brute (h : bruteOKr = true) (a b d : ℤ) (ha : |a| ≤ 30) (hb : |b| ≤ 10)
    (hd : |d| ≤ 10) : smallOKr a b d = true := by
  simp only [bruteOKr, List.all_eq_true, List.mem_range] at h
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hd' := abs_le.mp hd
  have := h (a + 30).toNat (by omega) (b + 10).toNat (by omega) (d + 10).toNat (by omega)
  rwa [show (((a + 30).toNat : ℕ) : ℤ) - 30 = a by omega,
    show (((b + 10).toNat : ℕ) : ℤ) - 10 = b by omega,
    show (((d + 10).toNat : ℕ) : ℤ) - 10 = d by omega] at this

theorem bruteOKr_ok : bruteOKr = true := by native_decide

/-- `|a| ≥ 31`, `|b|, |d| ≤ 10` force `|a + b log 2 + d log 3| ≥ 1`. -/
theorem one_le_abs_lam_of_big_a (a b d : ℤ) (ha : 31 ≤ |(a : ℝ)|) (hb : |(b : ℝ)| ≤ 10)
    (hd : |(d : ℝ)| ≤ 10) : 1 ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  have hl2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hl2p : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3p : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set Λ := (a : ℝ) + b * Real.log 2 + d * Real.log 3
  have e : (a : ℝ) = Λ - (b * Real.log 2 + d * Real.log 3) := by ring
  have t1 : |(a : ℝ)| ≤ |Λ| + |(b : ℝ) * Real.log 2 + d * Real.log 3| := by
    rw [e]; exact abs_sub _ _
  have t2 : |(b : ℝ) * Real.log 2 + d * Real.log 3| ≤ |(b : ℝ)| * Real.log 2 + |(d : ℝ)| * Real.log 3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hl2p, abs_of_nonneg hl3p]
  have t3 : |(b : ℝ)| * Real.log 2 ≤ 10 * 1 := by
    nlinarith [abs_nonneg (b : ℝ)]
  have t4 : |(d : ℝ)| * Real.log 3 ≤ 10 * 2 := by
    nlinarith [abs_nonneg (d : ℝ)]
  linarith

/-- **The finite range in Rhin's height, unconditionally:** `|a + b·log 2 + d·log 3| ≥ H'^(−10)`
for all integers `a, b, d` with `2 ≤ H' = max(|b|, |d|) ≤ 10^178`. -/
theorem log23_finite_range_rhin (a b d : ℤ) (h2 : 2 ≤ max |(b : ℝ)| |(d : ℝ)|)
    (hX : max |(b : ℝ)| |(d : ℝ)| ≤ 10 ^ 178) :
    (max |(b : ℝ)| |(d : ℝ)|) ^ (-(10 : ℝ)) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3| := by
  set H := max |(b : ℝ)| |(d : ℝ)| with hH
  by_cases s1 : (10 : ℝ) ^ 36 ≤ H
  · exact lat1.step_cover_rhin lat1_ok 36 (by rw [lat1_f]; norm_num) a b d s1
      (by rw [lat1_X, Nat.cast_pow, Nat.cast_ofNat]; linarith)
  by_cases s2 : (10 : ℝ) ^ 8 ≤ H
  · exact lat2.step_cover_rhin lat2_ok 8 (by rw [lat2_f]; norm_num) a b d s2
      (by rw [lat2_X, Nat.cast_pow, Nat.cast_ofNat]; linarith)
  by_cases s3 : (10 : ℝ) ^ 2 ≤ H
  · exact lat3.step_cover_rhin lat3_ok 2 (by rw [lat3_f]; norm_num) a b d s3
      (by rw [lat3_X, Nat.cast_pow, Nat.cast_ofNat]; linarith)
  by_cases s4 : (10 : ℝ) ^ 1 ≤ H
  · exact lat4.step_cover_rhin lat4_ok 1 (by rw [lat4_f]; norm_num) a b d s4
      (by rw [lat4_X, Nat.cast_pow, Nat.cast_ofNat]; linarith)
  push_neg at s4
  rw [pow_one] at s4
  have hb : |b| ≤ 10 := int_abs_le_ten_of (le_max_left _ _) s4
  have hd : |d| ≤ 10 := int_abs_le_ten_of (le_max_right _ _) s4
  have hbR : |(b : ℝ)| ≤ 10 := by have := le_max_left |(b : ℝ)| |(d : ℝ)|; linarith
  have hdR : |(d : ℝ)| ≤ 10 := by have := le_max_right |(b : ℝ)| |(d : ℝ)|; linarith
  by_cases ha : |a| ≤ 30
  · exact smallOKr_sound a b d (smallOKr_of_brute bruteOKr_ok a b d ha hb hd) h2
  · have ha' : (31 : ℝ) ≤ |(a : ℝ)| := by
      have : (31 : ℤ) ≤ |a| := by omega
      have h' : ((31 : ℤ) : ℝ) ≤ ((|a| : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'; exact h'
    have h1 := one_le_abs_lam_of_big_a a b d ha' hbR hdR
    have hHpos : (1 : ℝ) ≤ H := by linarith
    have : H ^ (-(10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hHpos (by norm_num)
    linarith

end CollatzMoonshot.FrontA.TwoLog
