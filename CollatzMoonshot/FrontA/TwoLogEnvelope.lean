/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogCert
import CollatzMoonshot.FrontA.RhinLiteApprox

/-!
# Envelope facts for product kernels, generic in the factor list

For a factor list `fs` (factors `Qᵢ` with weights `wᵢ`) and a scale `S`, put
`g(x) = ∏|Qᵢ(x)|^wᵢ / x^S` and `J(t) = ∫_a^b g(x)^(2t)/x dx`.  For a Rhin-type kernel
`H_t = ∏ Qᵢ^(2wᵢt)` at index `N = 2St` this `J(t)` is exactly the remainder integral
`∫_a^b H_t/x^(N+1)`.  Every non-degeneracy input of the determinant route is a fact about `J`:

* `Jint_zero`: `J(0) = log(b/a)`;
* `Jint_step_le`: a pointwise bound `g² ≤ κ` gives `J(t+1) ≤ κ·J(t)` (decay, `[3,4]` peak bound);
* `Jint_logConvex`: `J(t+1)² ≤ J(t)·J(t+2)` (Cauchy–Schwarz), so `J(t+1)/J(t)` never decreases;
* `Jint_ge_lowCert`: a **lower certificate** (chain of pieces with Taylor lower bounds
  `|Q(x)| ≥ |Q(m)| − |Q'(m)|h − |c₂|h²`, checked exactly) bounds `J(t)` from below;
* `Jint_lower_step`: base case `λ·J(0) ≤ J(1)` plus log-convexity give `λ·J(t) ≤ J(t+1)` for all `t`.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Set MeasureTheory

/-! ### Continuity -/

theorem prodR_cons (f : QFac) (fs : List QFac) (x : ℝ) :
    prodR (f :: fs) x = |f.evalR x| ^ f.w * prodR fs x := by
  simp [prodR]

theorem QFac.continuous_evalR (f : QFac) : Continuous f.evalR := by
  unfold QFac.evalR; fun_prop

theorem continuous_prodR (fs : List QFac) : Continuous (prodR fs) := by
  induction fs with
  | nil => exact (continuous_const (y := (1 : ℝ))).congr (fun x => by simp [prodR])
  | cons f fs ih =>
    have : prodR (f :: fs) = fun x => |f.evalR x| ^ f.w * prodR fs x := by
      funext x; exact prodR_cons f fs x
    rw [this]
    exact ((f.continuous_evalR.abs).pow f.w).mul ih

/-! ### The normalized step factor and the moment integrals -/

/-- `g(x) = ∏|Qᵢ(x)|^wᵢ / x^S`. -/
noncomputable def gK (fs : List QFac) (S : ℕ) (x : ℝ) : ℝ := prodR fs x / x ^ S

/-- `J(t) = ∫_a^b g(x)^(2t)/x dx`. -/
noncomputable def Jint (fs : List QFac) (S : ℕ) (a b : ℝ) (t : ℕ) : ℝ :=
  ∫ x in a..b, gK fs S x ^ (2 * t) / x

theorem gK_nonneg (fs : List QFac) (S : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ gK fs S x :=
  div_nonneg (prodR_nonneg fs x) (pow_pos hx S).le

theorem continuousOn_gK (fs : List QFac) (S : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (gK fs S) (Icc a b) :=
  show ContinuousOn (fun x => prodR fs x / x ^ S) (Icc a b) from
  (continuous_prodR fs).continuousOn.div (continuous_pow S).continuousOn
    (fun x hx => (pow_pos (by linarith [hx.1]) S).ne')

theorem continuousOn_Jintegrand (fs : List QFac) (S : ℕ) {a b : ℝ} (ha : 0 < a) (t : ℕ) :
    ContinuousOn (fun x => gK fs S x ^ (2 * t) / x) (Icc a b) :=
  ((continuousOn_gK fs S ha).pow _).div continuousOn_id
    (fun x hx => (by linarith [hx.1] : (0 : ℝ) < x).ne')

theorem Jintegrand_ii (fs : List QFac) (S : ℕ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (t : ℕ) :
    IntervalIntegrable (fun x => gK fs S x ^ (2 * t) / x) volume u v :=
  (continuousOn_Jintegrand fs S hu t).intervalIntegrable_of_Icc huv

theorem Jintegrand_nonneg (fs : List QFac) (S : ℕ) {x : ℝ} (hx : 0 < x) (t : ℕ) :
    0 ≤ gK fs S x ^ (2 * t) / x :=
  div_nonneg (pow_nonneg (gK_nonneg fs S hx) _) hx.le

theorem Jint_nonneg (fs : List QFac) (S : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (t : ℕ) :
    0 ≤ Jint fs S a b t :=
  intervalIntegral.integral_nonneg hab
    (fun x hx => Jintegrand_nonneg fs S (by linarith [hx.1]) t)

/-- `J(0) = log(b/a)`. -/
theorem Jint_zero (fs : List QFac) (S : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Jint fs S a b 0 = Real.log (b / a) := by
  unfold Jint
  simp only [mul_zero, pow_zero, one_div]
  exact integral_inv (by rw [uIcc_of_le hab]; exact fun h => by linarith [h.1])

/-- A sub-interval integral is at most the whole (nonnegative integrand). -/
theorem integral_le_Jint (fs : List QFac) (S : ℕ) {a b u v : ℝ} (ha : 0 < a) (hau : a ≤ u)
    (huv : u ≤ v) (hvb : v ≤ b) (t : ℕ) :
    (∫ x in u..v, gK fs S x ^ (2 * t) / x) ≤ Jint fs S a b t := by
  have hu : 0 < u := lt_of_lt_of_le ha hau
  have hv : 0 < v := lt_of_lt_of_le hu huv
  unfold Jint
  rw [← intervalIntegral.integral_add_adjacent_intervals (Jintegrand_ii fs S ha hau t)
      (Jintegrand_ii fs S hu (huv.trans hvb) t),
    ← intervalIntegral.integral_add_adjacent_intervals (Jintegrand_ii fs S hu huv t)
      (Jintegrand_ii fs S hv hvb t)]
  have h1 : 0 ≤ ∫ x in a..u, gK fs S x ^ (2 * t) / x :=
    intervalIntegral.integral_nonneg hau
      (fun x hx => Jintegrand_nonneg fs S (by linarith [hx.1]) t)
  have h2 : 0 ≤ ∫ x in v..b, gK fs S x ^ (2 * t) / x :=
    intervalIntegral.integral_nonneg hvb
      (fun x hx => Jintegrand_nonneg fs S (by linarith [hx.1]) t)
  linarith

/-- **Step upper bound.**  `g² ≤ κ` on `[a,b]` gives `J(t+1) ≤ κ·J(t)`. -/
theorem Jint_step_le (fs : List QFac) (S : ℕ) {a b κ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hκ : ∀ x ∈ Icc a b, gK fs S x ^ 2 ≤ κ) (t : ℕ) :
    Jint fs S a b (t + 1) ≤ κ * Jint fs S a b t := by
  unfold Jint
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (Jintegrand_ii fs S ha hab _)
    ((Jintegrand_ii fs S ha hab t).const_mul κ) ?_
  intro x hx
  have hx0 : 0 < x := by linarith [hx.1]
  rw [show 2 * (t + 1) = 2 + 2 * t by ring, pow_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hκ x hx) (Jintegrand_nonneg fs S hx0 t)

/-- **Log-convexity** `J(t+1)² ≤ J(t)·J(t+2)` (Cauchy–Schwarz with `u = g^t/√x`,
`v = g^(t+2)/√x`). -/
theorem Jint_logConvex (fs : List QFac) (S : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (t : ℕ) :
    Jint fs S a b (t + 1) ^ 2 ≤ Jint fs S a b t * Jint fs S a b (t + 2) := by
  have hsq : ∀ x ∈ Icc a b, Real.sqrt x ≠ 0 := fun x hx =>
    (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'
  have hcu : ContinuousOn (fun x => gK fs S x ^ t / Real.sqrt x) (Icc a b) :=
    ((continuousOn_gK fs S ha).pow t).div Real.continuous_sqrt.continuousOn hsq
  have hcv : ContinuousOn (fun x => gK fs S x ^ (t + 2) / Real.sqrt x) (Icc a b) :=
    ((continuousOn_gK fs S ha).pow (t + 2)).div Real.continuous_sqrt.continuousOn hsq
  have hunn : ∀ x ∈ Icc a b, 0 ≤ gK fs S x ^ t / Real.sqrt x := fun x hx =>
    div_nonneg (pow_nonneg (gK_nonneg fs S (by linarith [hx.1])) _) (Real.sqrt_nonneg _)
  have hvnn : ∀ x ∈ Icc a b, 0 ≤ gK fs S x ^ (t + 2) / Real.sqrt x := fun x hx =>
    div_nonneg (pow_nonneg (gK_nonneg fs S (by linarith [hx.1])) _) (Real.sqrt_nonneg _)
  have key : ∀ (m n : ℕ) {x : ℝ}, 0 < x →
      (gK fs S x ^ m / Real.sqrt x) * (gK fs S x ^ n / Real.sqrt x) = gK fs S x ^ (m + n) / x := by
    intro m n x hx
    rw [div_mul_div_comm, ← pow_add, Real.mul_self_sqrt hx.le]
  have hCS := interval_sq_integral_cauchySchwarz hab hcu hcv hunn hvnn
  have e1 : (∫ x in a..b, gK fs S x ^ t / Real.sqrt x * (gK fs S x ^ (t + 2) / Real.sqrt x))
      = Jint fs S a b (t + 1) := by
    unfold Jint
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hab] at hx
    show gK fs S x ^ t / Real.sqrt x * (gK fs S x ^ (t + 2) / Real.sqrt x)
      = gK fs S x ^ (2 * (t + 1)) / x
    rw [key t (t + 2) (by linarith [hx.1]), show t + (t + 2) = 2 * (t + 1) by ring]
  have e2 : (∫ x in a..b, (gK fs S x ^ t / Real.sqrt x) ^ 2) = Jint fs S a b t := by
    unfold Jint
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hab] at hx
    show (gK fs S x ^ t / Real.sqrt x) ^ 2 = gK fs S x ^ (2 * t) / x
    rw [sq, key t t (by linarith [hx.1]), two_mul]
  have e3 : (∫ x in a..b, (gK fs S x ^ (t + 2) / Real.sqrt x) ^ 2) = Jint fs S a b (t + 2) := by
    unfold Jint
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hab] at hx
    show (gK fs S x ^ (t + 2) / Real.sqrt x) ^ 2 = gK fs S x ^ (2 * (t + 2)) / x
    rw [sq, key (t + 2) (t + 2) (by linarith [hx.1]), two_mul]
  calc Jint fs S a b (t + 1) ^ 2
      = (∫ x in a..b, gK fs S x ^ t / Real.sqrt x * (gK fs S x ^ (t + 2) / Real.sqrt x)) ^ 2 := by
        rw [e1]
    _ ≤ (∫ x in a..b, (gK fs S x ^ t / Real.sqrt x) ^ 2)
          * (∫ x in a..b, (gK fs S x ^ (t + 2) / Real.sqrt x) ^ 2) := hCS
    _ = Jint fs S a b t * Jint fs S a b (t + 2) := by rw [e2, e3]

/-- **Lower steps from a base case.**  If `λ·J(0) ≤ J(1)` with `λ > 0` and `J(0) > 0`, then
`J(t) > 0` and `λ·J(t) ≤ J(t+1)` for every `t` (the ratio `J(t+1)/J(t)` never decreases). -/
theorem Jint_lower_step (fs : List QFac) (S : ℕ) {a b lam : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlam : 0 < lam) (h0 : 0 < Jint fs S a b 0)
    (hbase : lam * Jint fs S a b 0 ≤ Jint fs S a b 1) :
    ∀ t, 0 < Jint fs S a b t ∧ lam * Jint fs S a b t ≤ Jint fs S a b (t + 1) := by
  intro t
  induction t with
  | zero => exact ⟨h0, hbase⟩
  | succ n ih =>
    obtain ⟨hpos, hstep⟩ := ih
    have hpos1 : 0 < Jint fs S a b (n + 1) := lt_of_lt_of_le (mul_pos hlam hpos) hstep
    refine ⟨hpos1, ?_⟩
    have hlc := Jint_logConvex fs S ha hab n
    have hJ2 := Jint_nonneg fs S ha hab (n + 2)
    -- `λ·J(n+1)² ≤ J(n+1)·J(n+2)`, then cancel `J(n+1) > 0`
    have hkey : lam * Jint fs S a b (n + 1) ^ 2
        ≤ Jint fs S a b (n + 1) * Jint fs S a b (n + 2) := by
      calc lam * Jint fs S a b (n + 1) ^ 2
          ≤ lam * (Jint fs S a b n * Jint fs S a b (n + 2)) :=
            mul_le_mul_of_nonneg_left hlc hlam.le
        _ = (lam * Jint fs S a b n) * Jint fs S a b (n + 2) := by ring
        _ ≤ Jint fs S a b (n + 1) * Jint fs S a b (n + 2) :=
            mul_le_mul_of_nonneg_right hstep hJ2
    have h' : Jint fs S a b (n + 1) * (lam * Jint fs S a b (n + 1))
        ≤ Jint fs S a b (n + 1) * Jint fs S a b (n + 2) := by
      calc _ = lam * Jint fs S a b (n + 1) ^ 2 := by ring
        _ ≤ _ := hkey
    exact le_of_mul_le_mul_left h' hpos1

/-! ### Upper envelope from a partition certificate -/

/-- `coverOK` on `[lo, hi]` (`lo ≥ 1`) gives `g² ≤ A^(2S)` there. -/
theorem gK_sq_le_of_cover {fs : List QFac} {S : ℕ} {A lo hi : ℚ} {l : List ℚ}
    (hcert : coverOK fs S A lo hi l = true) (hlo : (1 : ℝ) ≤ lo) :
    ∀ x ∈ Icc (lo : ℝ) hi, gK fs S x ^ 2 ≤ ((A : ℝ) ^ S) ^ 2 := by
  intro x hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hb := coverOK_sound l lo hi hcert x hx.1 hx.2
  have hg : gK fs S x ≤ (A : ℝ) ^ S := by
    unfold gK
    rw [div_le_iff₀ (pow_pos hx0 S), ← mul_pow]
    exact hb
  exact pow_le_pow_left₀ (gK_nonneg fs S hx0) hg 2

/-! ### Lower envelope: Taylor lower bounds and the lower certificate -/

/-- Taylor minorant on `[m − h, m + h]`, clipped at `0`. -/
def QFac.lbnd (f : QFac) (m h : ℚ) : ℚ :=
  max 0 (|f.evalQ m| - |(f.c1 : ℚ) + 2 * f.c2 * m| * h - |(f.c2 : ℚ)| * h ^ 2)

theorem QFac.lbnd_nonneg (f : QFac) (m h : ℚ) : 0 ≤ f.lbnd m h := le_max_left _ _

/-- Reverse triangle inequality for a second-order Taylor expansion. -/
theorem abs_ge_of_taylor {y A B C d h : ℝ} (hy : y = A + B * d + C * d ^ 2) (hd : |d| ≤ h) :
    |A| - |B| * h - |C| * h ^ 2 ≤ |y| := by
  have hsq : d ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have e : A = y + (-(B * d)) + (-(C * d ^ 2)) := by rw [hy]; ring
  have h1 : |A| ≤ |y + (-(B * d))| + |-(C * d ^ 2)| := by rw [e]; exact abs_add_le _ _
  have h2 := abs_add_le y (-(B * d))
  have h3 : |-(B * d)| = |B| * |d| := by rw [abs_neg, abs_mul]
  have h4 : |-(C * d ^ 2)| = |C| * d ^ 2 := by
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg d)]
  have hB : |B| * |d| ≤ |B| * h := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have hC : |C| * d ^ 2 ≤ |C| * h ^ 2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
  linarith

theorem QFac.lbnd_le_abs_evalR (f : QFac) (m h : ℚ) {x : ℝ} (hx : |x - m| ≤ h) :
    (f.lbnd m h : ℝ) ≤ |f.evalR x| := by
  have hid : f.evalR x = ((f.evalQ m : ℚ) : ℝ) + ((f.c1 : ℝ) + 2 * f.c2 * m) * (x - m)
      + (f.c2 : ℝ) * (x - m) ^ 2 := by
    simp only [evalR, evalQ]; push_cast; ring
  have hT := abs_ge_of_taylor hid hx
  unfold lbnd
  rw [Rat.cast_max]
  refine max_le (by simp) ?_
  have key : (((|f.evalQ m| - |(f.c1 : ℚ) + 2 * f.c2 * m| * h - |(f.c2 : ℚ)| * h ^ 2 : ℚ)) : ℝ)
      = |((f.evalQ m : ℚ) : ℝ)| - |((f.c1 : ℝ) + 2 * f.c2 * m)| * h - |(f.c2 : ℝ)| * h ^ 2 := by
    push_cast; ring
  rw [key]; exact hT

/-- `∏ lbndᵢ^wᵢ`. -/
def prodLow (fs : List QFac) (m h : ℚ) : ℚ := (fs.map fun f => f.lbnd m h ^ f.w).prod

theorem prodLow_nonneg (fs : List QFac) (m h : ℚ) : 0 ≤ prodLow fs m h := by
  unfold prodLow
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (pow_nonneg (f.lbnd_nonneg m h) _) ih

theorem prodLow_le_prodR (fs : List QFac) (m h : ℚ) {x : ℝ} (hx : |x - m| ≤ h) :
    (prodLow fs m h : ℝ) ≤ prodR fs x := by
  induction fs with
  | nil => simp [prodLow, prodR]
  | cons f fs ih =>
    have e1 : prodLow (f :: fs) m h = f.lbnd m h ^ f.w * prodLow fs m h := by simp [prodLow]
    rw [e1, prodR_cons]
    push_cast
    have hf : ((f.lbnd m h : ℚ) : ℝ) ^ f.w ≤ |f.evalR x| ^ f.w :=
      pow_le_pow_left₀ (by exact_mod_cast f.lbnd_nonneg m h) (f.lbnd_le_abs_evalR m h hx) _
    have hL : (0 : ℝ) ≤ (prodLow fs m h : ℝ) := by exact_mod_cast prodLow_nonneg fs m h
    exact mul_le_mul hf ih hL (by positivity)

/-- The lower value of one piece `[u, v]` at moment `t`: `(v−u)·(L/v^S)^(2t)/v`. -/
def lowVal (fs : List QFac) (S t : ℕ) (u v : ℚ) : ℚ :=
  (v - u) * (prodLow fs ((u + v) / 2) ((v - u) / 2) / v ^ S) ^ (2 * t) / v

/-- **One piece.**  `(v−u)·(L/v^S)^(2t)/v ≤ ∫_u^v g^(2t)/x`. -/
theorem lowVal_le_integral (fs : List QFac) (S t : ℕ) {u v : ℚ} (hu : 0 < u) (huv : u ≤ v) :
    ((lowVal fs S t u v : ℚ) : ℝ) ≤ ∫ x in (u : ℝ)..(v : ℝ), gK fs S x ^ (2 * t) / x := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have huvR : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hvR : (0 : ℝ) < v := lt_of_lt_of_le huR huvR
  set L : ℝ := ((prodLow fs ((u + v) / 2) ((v - u) / 2) : ℚ) : ℝ) with hL
  have hL0 : 0 ≤ L := by rw [hL]; exact_mod_cast prodLow_nonneg _ _ _
  set c : ℝ := (L / (v : ℝ) ^ S) ^ (2 * t) / v with hc
  have hval : ((lowVal fs S t u v : ℚ) : ℝ) = ((v : ℝ) - u) * c := by
    rw [hc, hL]; unfold lowVal; push_cast; ring
  rw [hval]
  have hconst : (∫ _ in (u : ℝ)..(v : ℝ), c) = ((v : ℝ) - u) * c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← hconst]
  refine intervalIntegral.integral_mono_on huvR intervalIntegrable_const
    (Jintegrand_ii fs S huR huvR t) ?_
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le huR hx.1
  have hxm : |x - (((u + v) / 2 : ℚ) : ℝ)| ≤ (((v - u) / 2 : ℚ) : ℝ) := by
    push_cast; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hP : L ≤ prodR fs x := prodLow_le_prodR fs _ _ hxm
  have hg : L / (v : ℝ) ^ S ≤ gK fs S x := by
    unfold gK
    calc L / (v : ℝ) ^ S ≤ L / x ^ S :=
          div_le_div_of_nonneg_left hL0 (pow_pos hx0 S) (pow_le_pow_left₀ hx0.le hx.2 S)
      _ ≤ prodR fs x / x ^ S := div_le_div_of_nonneg_right hP (pow_pos hx0 S).le
  have hpow : (L / (v : ℝ) ^ S) ^ (2 * t) ≤ gK fs S x ^ (2 * t) :=
    pow_le_pow_left₀ (div_nonneg hL0 (pow_pos hvR S).le) hg _
  calc c = (L / (v : ℝ) ^ S) ^ (2 * t) / v := rfl
    _ ≤ (L / (v : ℝ) ^ S) ^ (2 * t) / x :=
        div_le_div_of_nonneg_left (pow_nonneg (div_nonneg hL0 (pow_pos hvR S).le) _) hx0 hx.2
    _ ≤ gK fs S x ^ (2 * t) / x := div_le_div_of_nonneg_right hpow hx0.le

/-- A lower certificate: a chain `u₀ < v₁ < v₂ < …` with integer weights `nₖ`, each piece checked
as `κD·nₖ ≤ lowVal`. -/
def lowCert (fs : List QFac) (S t : ℕ) (κD : ℚ) : ℚ → List (ℚ × ℕ) → Bool
  | _, [] => true
  | u, (v, n) :: rest =>
    decide (0 < u) && decide (u ≤ v) && decide (κD * n ≤ lowVal fs S t u v) &&
      lowCert fs S t κD v rest

/-- Total weight of a lower certificate. -/
def lowCount : List (ℚ × ℕ) → ℕ
  | [] => 0
  | (_, n) :: rest => n + lowCount rest

/-- Right end of the chain. -/
def chainEnd : ℚ → List (ℚ × ℕ) → ℚ
  | u, [] => u
  | _, (v, _) :: rest => chainEnd v rest

theorem le_chainEnd {fs : List QFac} {S t : ℕ} {κD : ℚ} :
    ∀ (l : List (ℚ × ℕ)) (u : ℚ), lowCert fs S t κD u l = true → u ≤ chainEnd u l
  | [], u, _ => le_rfl
  | (v, n) :: rest, u, h => by
    simp only [lowCert, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2.trans (le_chainEnd rest v h.2)

/-- **Soundness of the lower certificate.**  `κD·Σnₖ ≤ ∫_{u₀}^{end} g^(2t)/x`. -/
theorem lowCert_sound {fs : List QFac} {S t : ℕ} {κD : ℚ} :
    ∀ (l : List (ℚ × ℕ)) (u : ℚ), 0 < u → lowCert fs S t κD u l = true →
      ((κD : ℝ) * (lowCount l : ℝ)) ≤
        ∫ x in (u : ℝ)..((chainEnd u l : ℚ) : ℝ), gK fs S x ^ (2 * t) / x
  | [], u, _, _ => by simp [lowCount, chainEnd]
  | (v, n) :: rest, u, hu, h => by
    have h' := h
    simp only [lowCert, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨_, huv⟩, hpiece⟩, hrest⟩ := h'
    have hv : 0 < v := lt_of_lt_of_le hu huv
    have ih := lowCert_sound rest v hv hrest
    have hend : v ≤ chainEnd v rest := le_chainEnd rest v hrest
    have huR : (0 : ℝ) < u := by exact_mod_cast hu
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv
    have huvR : (u : ℝ) ≤ v := by exact_mod_cast huv
    have hendR : (v : ℝ) ≤ chainEnd v rest := by exact_mod_cast hend
    have hp := lowVal_le_integral fs S t hu huv
    have hpR : ((κD * n : ℚ) : ℝ) ≤ ((lowVal fs S t u v : ℚ) : ℝ) := by exact_mod_cast hpiece
    simp only [chainEnd, lowCount]
    rw [← intervalIntegral.integral_add_adjacent_intervals (Jintegrand_ii fs S huR huvR t)
      (Jintegrand_ii fs S hvR hendR t)]
    push_cast at hpR ⊢
    linarith [hp, ih, hpR]

/-- **Positivity of `J(t)` from one window with a nonzero lower bound.** -/
theorem Jint_pos_of_window (fs : List QFac) (S : ℕ) {a b : ℝ} {u v : ℚ} (ha : 0 < a)
    (hau : a ≤ u) (huv : u < v) (hvb : (v : ℝ) ≤ b)
    (hL : 0 < prodLow fs ((u + v) / 2) ((v - u) / 2)) (t : ℕ) : 0 < Jint fs S a b t := by
  have hu : (0 : ℚ) < u := by exact_mod_cast lt_of_lt_of_le ha hau
  have hpos : (0 : ℚ) < lowVal fs S t u v := by
    unfold lowVal
    have hv : (0 : ℚ) < v := hu.trans huv
    exact div_pos (mul_pos (sub_pos.mpr huv) (pow_pos (div_pos hL (pow_pos hv S)) _)) hv
  have h1 := lowVal_le_integral fs S t hu huv.le
  have h2 := integral_le_Jint fs S ha hau (by exact_mod_cast huv.le) hvb t
  have h3 : (0 : ℝ) < ((lowVal fs S t u v : ℚ) : ℝ) := by exact_mod_cast hpos
  linarith

/-- **Lower bound of `J(t)` from a lower certificate** placed inside `[a, b]`. -/
theorem Jint_ge_lowCert (fs : List QFac) (S t : ℕ) {a b : ℝ} {κD u₀ : ℚ}
    {l : List (ℚ × ℕ)} (ha : 0 < a) (hau : a ≤ u₀) (hend : ((chainEnd u₀ l : ℚ) : ℝ) ≤ b)
    (hcert : lowCert fs S t κD u₀ l = true) :
    (κD : ℝ) * (lowCount l : ℝ) ≤ Jint fs S a b t := by
  have hu : (0 : ℚ) < u₀ := by exact_mod_cast lt_of_lt_of_le ha hau
  have h1 := lowCert_sound l u₀ hu hcert
  have h2 := integral_le_Jint fs S ha hau (by exact_mod_cast le_chainEnd l u₀ hcert) hend t
  linarith

end CollatzMoonshot.FrontA.TwoLog
