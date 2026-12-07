/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogEnvelope

/-!
# Uniform-grid certificates (sup covers, upper and lower integral sums)

The certificates `coverOK`, `lowCert` carry an explicit list of break points.  At small
weight denominator the integrands `g^(2t)/x` are spread over the whole interval and the
certificates need thousands of pieces; a uniform grid needs no list at all.  This module gives,
for the grid `lo = x₀ < x₁ < … < xₙ = hi`, `xₖ = lo + k·(hi − lo)/n`:

* `coverU_sound`: a pointwise envelope `∏|Qᵢ(x)|^wᵢ ≤ (A·x)^S` from `n` piece checks;
* `Jint_le_upSumU`: `J(t) ≤ Σₖ (xₖ₊₁ − xₖ)·(B̄ₖ/xₖ^S)^(2t)/xₖ` (Taylor majorants `B̄ₖ`);
* `lowSumU_le_Jint`: `Σₖ (xₖ₊₁ − xₖ)·(B̲ₖ/xₖ₊₁^S)^(2t)/xₖ₊₁ ≤ J(t)` (Taylor minorants `B̲ₖ`);
* `Jint_lower_step_from`: log-convexity propagates a lower step `λ·J(t₁) ≤ J(t₁+1)` to every
  `t ≥ t₁` (`Jint_lower_step` is the case `t₁ = 0`).
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Set

/-- The uniform grid point `lo + k·(hi − lo)/n`. -/
def gridPt (lo hi : ℚ) (n k : ℕ) : ℚ := lo + k * ((hi - lo) / n)

theorem gridPt_zero (lo hi : ℚ) (n : ℕ) : gridPt lo hi n 0 = lo := by simp [gridPt]

theorem gridPt_n (lo hi : ℚ) {n : ℕ} (hn : 0 < n) : gridPt lo hi n n = hi := by
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [gridPt]; field_simp; ring

theorem gridPt_mono (lo hi : ℚ) (n : ℕ) (hlohi : lo ≤ hi) {j k : ℕ} (hjk : j ≤ k) :
    gridPt lo hi n j ≤ gridPt lo hi n k := by
  unfold gridPt
  have hw : 0 ≤ (hi - lo) / n := div_nonneg (by linarith) (Nat.cast_nonneg n)
  have : (j : ℚ) ≤ k := by exact_mod_cast hjk
  nlinarith

theorem lo_le_gridPt (lo hi : ℚ) (n : ℕ) (hlohi : lo ≤ hi) (k : ℕ) : lo ≤ gridPt lo hi n k := by
  have := gridPt_mono lo hi n hlohi (Nat.zero_le k); rwa [gridPt_zero] at this

/-- Every `x ∈ [lo, x_(m+1)]` lies in some grid piece `[x_k, x_(k+1)]`, `k ≤ m`. -/
theorem exists_piece (lo hi : ℚ) (n : ℕ) (hlohi : lo ≤ hi) {x : ℝ} (hx : (lo : ℝ) ≤ x) :
    ∀ m : ℕ, x ≤ (gridPt lo hi n (m + 1) : ℝ) →
      ∃ k ≤ m, (gridPt lo hi n k : ℝ) ≤ x ∧ x ≤ (gridPt lo hi n (k + 1) : ℝ)
  | 0, h => ⟨0, le_rfl, by rw [gridPt_zero]; exact hx, h⟩
  | m + 1, h => by
    by_cases h' : x ≤ (gridPt lo hi n (m + 1) : ℝ)
    · obtain ⟨k, hk, h1, h2⟩ := exists_piece lo hi n hlohi hx m h'
      exact ⟨k, by omega, h1, h2⟩
    · exact ⟨m + 1, le_rfl, (not_le.mp h').le, h⟩

/-! ### Uniform sup cover -/

/-- All `n` uniform pieces of `[lo, hi]` pass `pieceOK`. -/
def coverU (fs : List QFac) (S : ℕ) (A lo hi : ℚ) (n : ℕ) : Bool :=
  decide (0 < n) && decide (lo ≤ hi) &&
    (List.range n).all fun k => pieceOK fs S A (gridPt lo hi n k) (gridPt lo hi n (k + 1))

theorem coverU_sound {fs : List QFac} {S : ℕ} {A lo hi : ℚ} {n : ℕ}
    (h : coverU fs S A lo hi n = true) :
    ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ hi → prodR fs x ≤ ((A : ℝ) * x) ^ S := by
  intro x hlo hhi
  simp only [coverU, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hn, hlohi⟩, hall⟩ := h
  have hend : x ≤ (gridPt lo hi n ((n - 1) + 1) : ℝ) := by
    rw [Nat.sub_add_cancel hn, gridPt_n lo hi hn]; exact hhi
  obtain ⟨k, hk, h1, h2⟩ := exists_piece lo hi n hlohi hlo (n - 1) hend
  exact pieceOK_sound (hall k (by omega)) h1 h2

/-- `coverU` gives `g² ≤ A^(2S)` (as `gK_sq_le_of_cover`). -/
theorem gK_sq_le_of_coverU {fs : List QFac} {S : ℕ} {A lo hi : ℚ} {n : ℕ}
    (hcert : coverU fs S A lo hi n = true) (hlo : (1 : ℝ) ≤ lo) (hA : 0 ≤ A) :
    ∀ x ∈ Icc (lo : ℝ) hi, gK fs S x ^ 2 ≤ ((A : ℝ) ^ S) ^ 2 := by
  intro x hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hb := coverU_sound hcert x hx.1 hx.2
  have hg : gK fs S x ≤ (A : ℝ) ^ S := by
    unfold gK
    rw [div_le_iff₀ (pow_pos hx0 S), ← mul_pow]
    exact hb
  exact pow_le_pow_left₀ (gK_nonneg fs S hx0) hg 2

/-! ### Upper integral sums -/

/-- The upper value of one piece `[u, v]` at moment `t`: `(v−u)·(B̄/u^S)^(2t)/u`. -/
def upVal (fs : List QFac) (S t : ℕ) (u v : ℚ) : ℚ :=
  (v - u) * (prodBnd fs ((u + v) / 2) ((v - u) / 2) / u ^ S) ^ (2 * t) / u

theorem integral_le_upVal (fs : List QFac) (S t : ℕ) {u v : ℚ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ x in (u : ℝ)..(v : ℝ), gK fs S x ^ (2 * t) / x) ≤ ((upVal fs S t u v : ℚ) : ℝ) := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have huvR : (u : ℝ) ≤ v := by exact_mod_cast huv
  set B : ℝ := ((prodBnd fs ((u + v) / 2) ((v - u) / 2) : ℚ) : ℝ) with hB
  set c : ℝ := (B / (u : ℝ) ^ S) ^ (2 * t) / u with hc
  have hval : ((upVal fs S t u v : ℚ) : ℝ) = ((v : ℝ) - u) * c := by
    rw [hc, hB]; unfold upVal; push_cast; ring
  rw [hval]
  have hconst : (∫ _ in (u : ℝ)..(v : ℝ), c) = ((v : ℝ) - u) * c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← hconst]
  refine intervalIntegral.integral_mono_on huvR (Jintegrand_ii fs S huR huvR t)
    intervalIntegrable_const ?_
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le huR hx.1
  have hxm : |x - (((u + v) / 2 : ℚ) : ℝ)| ≤ (((v - u) / 2 : ℚ) : ℝ) := by
    push_cast; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hP : prodR fs x ≤ B := prodR_le_prodBnd fs _ _ hxm
  have hB0 : 0 ≤ B := le_trans (prodR_nonneg fs x) hP
  have hg : gK fs S x ≤ B / (u : ℝ) ^ S := by
    unfold gK
    calc prodR fs x / x ^ S ≤ B / x ^ S := div_le_div_of_nonneg_right hP (pow_pos hx0 S).le
      _ ≤ B / (u : ℝ) ^ S :=
          div_le_div_of_nonneg_left hB0 (pow_pos huR S) (pow_le_pow_left₀ huR.le hx.1 S)
  have hpow : gK fs S x ^ (2 * t) ≤ (B / (u : ℝ) ^ S) ^ (2 * t) :=
    pow_le_pow_left₀ (gK_nonneg fs S hx0) hg _
  calc gK fs S x ^ (2 * t) / x ≤ (B / (u : ℝ) ^ S) ^ (2 * t) / x :=
        div_le_div_of_nonneg_right hpow hx0.le
    _ ≤ (B / (u : ℝ) ^ S) ^ (2 * t) / u :=
        div_le_div_of_nonneg_left (pow_nonneg (div_nonneg hB0 (pow_pos huR S).le) _) huR hx.1
    _ = c := rfl

/-- The uniform upper sum. -/
def upSumU (fs : List QFac) (S t : ℕ) (lo hi : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, upVal fs S t (gridPt lo hi n k) (gridPt lo hi n (k + 1))

/-- The uniform lower sum. -/
def lowSumU (fs : List QFac) (S t : ℕ) (lo hi : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, lowVal fs S t (gridPt lo hi n k) (gridPt lo hi n (k + 1))

theorem Jint_eq_sum_grid (fs : List QFac) (S t : ℕ) {lo hi : ℚ} {n : ℕ} (hlo : 0 < lo)
    (hlohi : lo ≤ hi) (hn : 0 < n) :
    Jint fs S lo hi t = ∑ k ∈ Finset.range n,
      ∫ x in ((gridPt lo hi n k : ℚ) : ℝ)..((gridPt lo hi n (k + 1) : ℚ) : ℝ),
        gK fs S x ^ (2 * t) / x := by
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k => ((gridPt lo hi n k : ℚ) : ℝ))]
  · simp only [gridPt_zero, gridPt_n lo hi hn]; rfl
  · intro k _
    have h0 : (0 : ℝ) < (gridPt lo hi n k : ℚ) := by
      exact_mod_cast lt_of_lt_of_le hlo (lo_le_gridPt lo hi n hlohi k)
    have h1 : ((gridPt lo hi n k : ℚ) : ℝ) ≤ (gridPt lo hi n (k + 1) : ℚ) := by
      exact_mod_cast gridPt_mono lo hi n hlohi (Nat.le_succ k)
    exact Jintegrand_ii fs S h0 h1 t

/-- **Upper bound of `J(t)` by the uniform upper sum.** -/
theorem Jint_le_upSumU (fs : List QFac) (S t : ℕ) {lo hi : ℚ} {n : ℕ} (hlo : 0 < lo)
    (hlohi : lo ≤ hi) (hn : 0 < n) :
    Jint fs S lo hi t ≤ ((upSumU fs S t lo hi n : ℚ) : ℝ) := by
  rw [Jint_eq_sum_grid fs S t hlo hlohi hn, upSumU, Rat.cast_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  exact integral_le_upVal fs S t (lt_of_lt_of_le hlo (lo_le_gridPt lo hi n hlohi k))
    (gridPt_mono lo hi n hlohi (Nat.le_succ k))

/-- **Lower bound of `J(t)` by the uniform lower sum.** -/
theorem lowSumU_le_Jint (fs : List QFac) (S t : ℕ) {lo hi : ℚ} {n : ℕ} (hlo : 0 < lo)
    (hlohi : lo ≤ hi) (hn : 0 < n) :
    ((lowSumU fs S t lo hi n : ℚ) : ℝ) ≤ Jint fs S lo hi t := by
  rw [Jint_eq_sum_grid fs S t hlo hlohi hn, lowSumU, Rat.cast_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  exact lowVal_le_integral fs S t (lt_of_lt_of_le hlo (lo_le_gridPt lo hi n hlohi k))
    (gridPt_mono lo hi n hlohi (Nat.le_succ k))

/-! ### Log-convexity from a later base case -/

/-- **Lower steps from a base case at `t₁`.**  If `λ·J(t₁) ≤ J(t₁+1)` with `λ > 0` and
`J(t₁) > 0`, then `λ·J(t) ≤ J(t+1)` for every `t ≥ t₁`. -/
theorem Jint_lower_step_from (fs : List QFac) (S : ℕ) {a b lam : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlam : 0 < lam) (t₁ : ℕ) (h0 : 0 < Jint fs S a b t₁)
    (hbase : lam * Jint fs S a b t₁ ≤ Jint fs S a b (t₁ + 1)) :
    ∀ s, 0 < Jint fs S a b (t₁ + s) ∧
      lam * Jint fs S a b (t₁ + s) ≤ Jint fs S a b (t₁ + s + 1) := by
  intro s
  induction s with
  | zero => exact ⟨h0, hbase⟩
  | succ n ih =>
    obtain ⟨hpos, hstep⟩ := ih
    have hpos1 : 0 < Jint fs S a b (t₁ + n + 1) := lt_of_lt_of_le (mul_pos hlam hpos) hstep
    rw [show t₁ + (n + 1) = t₁ + n + 1 by ring]
    refine ⟨hpos1, ?_⟩
    have hlc := Jint_logConvex fs S ha hab (t₁ + n)
    have hJ2 := Jint_nonneg fs S ha hab (t₁ + n + 2)
    have hkey : lam * Jint fs S a b (t₁ + n + 1) ^ 2
        ≤ Jint fs S a b (t₁ + n + 1) * Jint fs S a b (t₁ + n + 2) := by
      calc lam * Jint fs S a b (t₁ + n + 1) ^ 2
          ≤ lam * (Jint fs S a b (t₁ + n) * Jint fs S a b (t₁ + n + 2)) :=
            mul_le_mul_of_nonneg_left hlc hlam.le
        _ = (lam * Jint fs S a b (t₁ + n)) * Jint fs S a b (t₁ + n + 2) := by ring
        _ ≤ Jint fs S a b (t₁ + n + 1) * Jint fs S a b (t₁ + n + 2) :=
            mul_le_mul_of_nonneg_right hstep hJ2
    have h' : Jint fs S a b (t₁ + n + 1) * (lam * Jint fs S a b (t₁ + n + 1))
        ≤ Jint fs S a b (t₁ + n + 1) * Jint fs S a b (t₁ + n + 1 + 1) := by
      calc _ = lam * Jint fs S a b (t₁ + n + 1) ^ 2 := by ring
        _ ≤ _ := hkey
    exact le_of_mul_le_mul_left h' hpos1

end CollatzMoonshot.FrontA.TwoLog
