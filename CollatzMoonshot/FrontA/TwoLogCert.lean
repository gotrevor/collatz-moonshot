/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Kernel-checked sup-norm certificates for products of quadratic factors

For a list of integer factors `Qᵢ(x) = c₀ + c₁x + c₂x²` with weights `wᵢ`, the remainder leaf of a
Rhin-type kernel needs

      `∏ |Qᵢ(x)|^wᵢ ≤ (A·x)^S`      for all `x ∈ [lo, hi]`.

This module proves it from a finite **partition certificate** checked by evaluation: on each piece
`[u, v]` (midpoint `m`, half-width `h`) the Taylor bound
`|Q(x)| ≤ |Q(m)| + |Q'(m)|·h + |c₂|·h²` majorizes every factor, and the rational inequality
`∏ (bound)^wᵢ ≤ (A·u)^S` is checked exactly (`coverOK`).  Soundness: `coverOK_sound`.
-/

namespace CollatzMoonshot.FrontA.TwoLog

/-- A factor `c₀ + c₁x + c₂x²` with weight `w`. -/
structure QFac where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  w : ℕ
deriving DecidableEq, Repr

namespace QFac

/-- Rational evaluation. -/
def evalQ (f : QFac) (x : ℚ) : ℚ := f.c0 + f.c1 * x + f.c2 * x ^ 2

/-- Real evaluation. -/
noncomputable def evalR (f : QFac) (x : ℝ) : ℝ := f.c0 + f.c1 * x + f.c2 * x ^ 2

/-- Taylor majorant on `[m − h, m + h]`. -/
def bnd (f : QFac) (m h : ℚ) : ℚ := |f.evalQ m| + |(f.c1 : ℚ) + 2 * f.c2 * m| * h + |(f.c2 : ℚ)| * h ^ 2

theorem bnd_nonneg (f : QFac) (m h : ℚ) (hh : 0 ≤ h) : 0 ≤ f.bnd m h := by
  unfold bnd; positivity

theorem abs_evalR_le (f : QFac) (m h : ℚ) {x : ℝ} (hx : |x - m| ≤ h) :
    |f.evalR x| ≤ (f.bnd m h : ℝ) := by
  have hh : (0 : ℝ) ≤ h := le_trans (abs_nonneg _) hx
  have hid : f.evalR x = ((f.evalQ m : ℚ) : ℝ) + (((f.c1 : ℚ) + 2 * f.c2 * m : ℚ) : ℝ) * (x - m)
      + (f.c2 : ℝ) * (x - m) ^ 2 := by
    simp only [evalR, evalQ]; push_cast; ring
  have hsq : (x - m) ^ 2 ≤ (h : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [hid]
  unfold bnd
  push_cast
  calc |((f.evalQ m : ℚ) : ℝ) + ((f.c1 : ℝ) + 2 * f.c2 * m) * (x - m) + (f.c2 : ℝ) * (x - m) ^ 2|
      ≤ |((f.evalQ m : ℚ) : ℝ)| + |((f.c1 : ℝ) + 2 * f.c2 * m)| * |x - m|
          + |(f.c2 : ℝ)| * (x - m) ^ 2 := by
        have h1 := abs_add_le (((f.evalQ m : ℚ) : ℝ) + ((f.c1 : ℝ) + 2 * f.c2 * m) * (x - m))
          ((f.c2 : ℝ) * (x - m) ^ 2)
        have h2 := abs_add_le ((f.evalQ m : ℚ) : ℝ) (((f.c1 : ℝ) + 2 * f.c2 * m) * (x - m))
        have h3 : |(f.c2 : ℝ) * (x - m) ^ 2| = |(f.c2 : ℝ)| * (x - m) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (x - (m : ℝ)))]
        have h4 : |((f.c1 : ℝ) + 2 * f.c2 * m) * (x - m)| = |((f.c1 : ℝ) + 2 * f.c2 * m)| * |x - m| :=
          abs_mul _ _
        linarith
    _ ≤ |((f.evalQ m : ℚ) : ℝ)| + |((f.c1 : ℝ) + 2 * f.c2 * m)| * h + |(f.c2 : ℝ)| * h ^ 2 := by
        gcongr

end QFac

/-- `∏ |Qᵢ(x)|^wᵢ`. -/
noncomputable def prodR (fs : List QFac) (x : ℝ) : ℝ := (fs.map fun f => |f.evalR x| ^ f.w).prod

/-- `∏ bndᵢ^wᵢ`. -/
def prodBnd (fs : List QFac) (m h : ℚ) : ℚ := (fs.map fun f => f.bnd m h ^ f.w).prod

theorem prodR_nonneg (fs : List QFac) (x : ℝ) : 0 ≤ prodR fs x := by
  unfold prodR
  induction fs with
  | nil => simp
  | cons f fs ih => simp only [List.map_cons, List.prod_cons]; positivity

theorem prodR_le_prodBnd (fs : List QFac) (m h : ℚ) {x : ℝ} (hx : |x - m| ≤ h) :
    prodR fs x ≤ (prodBnd fs m h : ℝ) := by
  have hh : (0 : ℚ) ≤ h := by exact_mod_cast le_trans (abs_nonneg _) hx
  unfold prodR prodBnd
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons]
    push_cast
    have hf : |f.evalR x| ^ f.w ≤ ((f.bnd m h : ℚ) : ℝ) ^ f.w :=
      pow_le_pow_left₀ (abs_nonneg _) (f.abs_evalR_le m h hx) _
    have hrest_nn : 0 ≤ (fs.map fun f => |f.evalR x| ^ f.w).prod := by
      have := prodR_nonneg fs x; unfold prodR at this; exact this
    have hb_nn : (0 : ℝ) ≤ ((f.bnd m h : ℚ) : ℝ) ^ f.w := by
      have := f.bnd_nonneg m h hh; positivity

    exact mul_le_mul hf ih hrest_nn hb_nn

/-- One piece `[u, v]` of the certificate. -/
def pieceOK (fs : List QFac) (S : ℕ) (A u v : ℚ) : Bool :=
  decide (0 < u) && decide (u ≤ v) && decide (0 ≤ A) &&
    decide (prodBnd fs ((u + v) / 2) ((v - u) / 2) ≤ (A * u) ^ S)

theorem pieceOK_sound {fs : List QFac} {S : ℕ} {A u v : ℚ} (h : pieceOK fs S A u v = true)
    {x : ℝ} (hux : (u : ℝ) ≤ x) (hxv : x ≤ v) : prodR fs x ≤ ((A : ℝ) * x) ^ S := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu, huv⟩, hA⟩, hc⟩ := h
  have hx : |x - (((u + v) / 2 : ℚ) : ℝ)| ≤ (((v - u) / 2 : ℚ) : ℝ) := by
    push_cast; rw [abs_le]; constructor <;> linarith
  have h1 := prodR_le_prodBnd fs _ _ hx
  have h2 : ((prodBnd fs ((u + v) / 2) ((v - u) / 2) : ℚ) : ℝ) ≤ (((A * u) ^ S : ℚ) : ℝ) := by
    exact_mod_cast hc
  have h3 : (((A * u) ^ S : ℚ) : ℝ) ≤ ((A : ℝ) * x) ^ S := by
    push_cast
    have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu.le
    have hA' : (0 : ℝ) ≤ A := by exact_mod_cast hA
    exact pow_le_pow_left₀ (mul_nonneg hA' hu') (mul_le_mul_of_nonneg_left hux hA') S
  linarith

/-- A chain of pieces `[lo, b₁], [b₁, b₂], …` reaching past `hi`. -/
def coverOK (fs : List QFac) (S : ℕ) (A : ℚ) : ℚ → ℚ → List ℚ → Bool
  | _, _, [] => false
  | lo, hi, [b] => pieceOK fs S A lo b && decide (hi ≤ b)
  | lo, hi, b :: c :: rest => pieceOK fs S A lo b && coverOK fs S A b hi (c :: rest)

/-- **Soundness of the partition certificate.** -/
theorem coverOK_sound {fs : List QFac} {S : ℕ} {A : ℚ} :
    ∀ (l : List ℚ) (lo hi : ℚ), coverOK fs S A lo hi l = true →
      ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ hi → prodR fs x ≤ ((A : ℝ) * x) ^ S
  | [], _, _, h => by simp [coverOK] at h
  | [b], lo, hi, h => by
    intro x hlo hhi
    simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have hb : (hi : ℝ) ≤ b := by exact_mod_cast h.2
    exact pieceOK_sound h.1 hlo (hhi.trans hb)
  | b :: c :: rest, lo, hi, h => by
    intro x hlo hhi
    simp only [coverOK, Bool.and_eq_true] at h
    rcases le_or_gt x b with hxb | hxb
    · exact pieceOK_sound h.1 hlo hxb
    · exact coverOK_sound (c :: rest) b hi h.2 x hxb.le hhi

end CollatzMoonshot.FrontA.TwoLog
