/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelSeven
import CollatzMoonshot.FrontA.TwoLogCert

/-!
# The seven-factor kernel's pointwise envelope, by partition certificate

Links the kernel `sevenKernel t` to the factor list `fs7` of `TwoLogCert` and reduces the two
remainder leaves to the `t`-independent inequality `∏|Qᵢ(x)|^wᵢ ≤ (A·x)^1000` on `[2,3]` and
`[3,4]`, `A = 2177/10000`, which `coverOK` checks on an explicit partition.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial

/-- The seven factors with their weights, as `c₀ + c₁x + c₂x²`. -/
def fs7 : List QFac :=
  [⟨-3, 1, 0, kw1⟩, ⟨-2, 1, 0, kw2⟩, ⟨-4, 1, 0, kw3⟩, ⟨-12, 5, 0, kw4⟩,
    ⟨144, -102, 17, kw5⟩, ⟨144, -108, 19, kw6⟩, ⟨48, -35, 6, kw7⟩]

theorem eval_Q1 (x : ℝ) : (rhinLiteQ1.map (Int.castRingHom ℝ)).eval x = x - 3 := by
  simp [rhinLiteQ1] <;> ring
theorem eval_Q2 (x : ℝ) : (rhinLiteQ2.map (Int.castRingHom ℝ)).eval x = x - 2 := by
  simp [rhinLiteQ2] <;> ring
theorem eval_Q3 (x : ℝ) : (rhinLiteQ3.map (Int.castRingHom ℝ)).eval x = x - 4 := by
  simp [rhinLiteQ3] <;> ring
theorem eval_Q4 (x : ℝ) : (rhinLiteQ4.map (Int.castRingHom ℝ)).eval x = 5 * x - 12 := by
  simp [rhinLiteQ4] <;> ring
theorem eval_Q5 (x : ℝ) :
    (rhinLiteQ5.map (Int.castRingHom ℝ)).eval x = 17 * x ^ 2 - 102 * x + 144 := by
  simp [rhinLiteQ5] <;> ring
theorem eval_Q6 (x : ℝ) :
    (rhinLiteQ6.map (Int.castRingHom ℝ)).eval x = 19 * x ^ 2 - 108 * x + 144 := by
  simp [rhinLiteQ6] <;> ring
theorem eval_Q7 (x : ℝ) : (kQ7.map (Int.castRingHom ℝ)).eval x = 6 * x ^ 2 - 35 * x + 48 := by
  simp [kQ7] <;> ring

/-- `|H_t(x)| = (∏|Qᵢ(x)|^wᵢ)^(2t)`. -/
theorem abs_sevenKernel_eval (t : ℕ) (x : ℝ) :
    |((sevenKernel t).map (Int.castRingHom ℝ)).eval x| = (prodR fs7 x) ^ (2 * t) := by
  simp only [sevenKernel, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
    Polynomial.eval_pow, eval_Q1, eval_Q2, eval_Q3, eval_Q4, eval_Q5, eval_Q6, eval_Q7,
    prodR, fs7, QFac.evalR, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, abs_mul, abs_pow, mul_one, mul_pow, ← pow_mul]
  push_cast
  ring_nf

theorem coverOK_A_nonneg {fs : List QFac} {S : ℕ} {A lo hi : ℚ} {l : List ℚ}
    (h : coverOK fs S A lo hi l = true) : 0 ≤ A := by
  cases l with
  | nil => simp [coverOK] at h
  | cons b rest =>
    cases rest with
    | nil =>
      simp only [coverOK, pieceOK, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.2
    | cons c rest' =>
      simp only [coverOK, pieceOK, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.2

theorem sevenKernel_pointwise {A : ℚ} {lo hi : ℚ} {l : List ℚ}
    (hcert : coverOK fs7 1000 A lo hi l = true) (hlo : (1 : ℝ) ≤ lo) (t : ℕ) {x : ℝ}
    (hx1 : (lo : ℝ) ≤ x) (hx2 : x ≤ hi) :
    |((sevenKernel t).map (Int.castRingHom ℝ)).eval x / x ^ (sevenIndex t + 1)|
      ≤ (A : ℝ) ^ sevenIndex t := by
  have hxpos : 0 < x := by linarith
  have hb := coverOK_sound l lo hi hcert x hx1 hx2
  have hA : (0 : ℝ) ≤ A := by exact_mod_cast coverOK_A_nonneg hcert
  rw [abs_div, abs_sevenKernel_eval, abs_of_pos (pow_pos hxpos _)]
  have hp := prodR_nonneg fs7 x
  have h1 : (prodR fs7 x) ^ (2 * t) ≤ (((A : ℝ) * x) ^ 1000) ^ (2 * t) :=
    pow_le_pow_left₀ hp hb _
  have h2 : (((A : ℝ) * x) ^ 1000) ^ (2 * t) = (A : ℝ) ^ sevenIndex t * x ^ sevenIndex t := by
    rw [← pow_mul, mul_pow, sevenIndex]; ring_nf
  rw [div_le_iff₀ (pow_pos hxpos _), pow_succ]
  calc (prodR fs7 x) ^ (2 * t) ≤ (A : ℝ) ^ sevenIndex t * x ^ sevenIndex t := h1.trans h2.le
    _ ≤ (A : ℝ) ^ sevenIndex t * (x ^ sevenIndex t * x) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA _)
        nlinarith [pow_pos hxpos (sevenIndex t)]

/-- The remainder integral from the pointwise envelope (`b − a ≤ 1`). -/
theorem sevenKernel_rem_of_cert {A : ℚ} {lo hi : ℚ} {l : List ℚ}
    (hcert : coverOK fs7 1000 A lo hi l = true) (hlo : (1 : ℝ) ≤ lo) (hlohi : (lo : ℝ) ≤ hi)
    (hlen : (hi : ℝ) - lo ≤ 1) (t : ℕ) :
    |kInt sevenKernel sevenIndex lo hi t| ≤ 1 * (A : ℝ) ^ sevenIndex t := by
  unfold kInt
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (lo : ℝ)) (b := hi)
    (C := (A : ℝ) ^ sevenIndex t)
    (f := fun x => ((sevenKernel t).map (Int.castRingHom ℝ)).eval x / x ^ (sevenIndex t + 1))
    (fun x hx => by
      rw [Set.uIoc_of_le hlohi] at hx
      exact sevenKernel_pointwise hcert hlo t hx.1.le hx.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (hi : ℝ) - lo by linarith)] at h
  have hA0 : (0 : ℝ) ≤ (A : ℝ) ^ sevenIndex t :=
    pow_nonneg (by exact_mod_cast coverOK_A_nonneg hcert) _
  calc _ ≤ (A : ℝ) ^ sevenIndex t * ((hi : ℝ) - lo) := h
    _ ≤ (A : ℝ) ^ sevenIndex t * 1 := mul_le_mul_of_nonneg_left hlen hA0
    _ = 1 * (A : ℝ) ^ sevenIndex t := by ring

/-! ### Central coefficient: alternating-sign coefficients and one evaluation at `−ρ` -/

/-- `(−1)^k·[x^k]p ≥ 0` for all `k` (i.e. `p(−x)` has nonnegative coefficients). -/
def AltNonneg (p : ℤ[X]) : Prop := ∀ k, 0 ≤ (-1 : ℤ) ^ k * p.coeff k

theorem AltNonneg.mul {p q : ℤ[X]} (hp : AltNonneg p) (hq : AltNonneg q) : AltNonneg (p * q) := by
  intro k
  rw [Polynomial.coeff_mul, Finset.mul_sum]
  apply Finset.sum_nonneg
  rintro ⟨i, j⟩ hij
  have hk : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have : (-1 : ℤ) ^ k * (p.coeff i * q.coeff j)
      = ((-1 : ℤ) ^ i * p.coeff i) * ((-1 : ℤ) ^ j * q.coeff j) := by
    rw [← hk, pow_add]; ring
  rw [this]; exact mul_nonneg (hp i) (hq j)

theorem AltNonneg.one : AltNonneg (1 : ℤ[X]) := by
  intro k; rw [Polynomial.coeff_one]; split_ifs with h
  · subst h; simp
  · simp

theorem AltNonneg.pow {p : ℤ[X]} (hp : AltNonneg p) : ∀ n, AltNonneg (p ^ n)
  | 0 => by simpa using AltNonneg.one
  | n + 1 => by rw [pow_succ]; exact (AltNonneg.pow hp n).mul hp

/-- Coefficient check for a polynomial of degree `≤ 2`. -/
theorem altNonneg_of_deg2 {p : ℤ[X]} (a b c : ℤ) (hp : p = C a * X ^ 2 + C b * X + C c)
    (ha : 0 ≤ a) (hb : b ≤ 0) (hc : 0 ≤ c) : AltNonneg p := by
  intro k
  subst hp
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;> simp <;> linarith
  · have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    simp [h0, h1, h2]

theorem sevenKernel_altNonneg (t : ℕ) : AltNonneg (sevenKernel t) := by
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
  have s7 : AltNonneg kQ7 :=
    altNonneg_of_deg2 6 (-35) 48 (by simp [kQ7]; ring) (by norm_num) (by norm_num) (by norm_num)
  have e : ∀ (Q : ℤ[X]) (w : ℕ), Q ^ (2 * w * t) = (Q ^ 2) ^ (w * t) := fun Q w => by
    rw [← pow_mul]; congr 1; ring
  rw [sevenKernel, e rhinLiteQ1, e rhinLiteQ2, e rhinLiteQ3, e rhinLiteQ4, e rhinLiteQ5,
    e rhinLiteQ6, e kQ7]
  exact (((((((s1.pow _).mul (s2.pow _)).mul (s3.pow _)).mul (s4.pow _)).mul
    ((s5.pow 2).pow _)).mul ((s6.pow 2).pow _)).mul ((s7.pow 2).pow _))

/-- For `AltNonneg p`, `ρ > 0` and even `N`: `[x^N]p · ρ^N ≤ p(−ρ)`. -/
theorem coeff_mul_pow_le_eval_neg {p : ℤ[X]} (hp : AltNonneg p) {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ}
    (hN : Even N) : (p.coeff N : ℝ) * ρ ^ N ≤ (p.map (Int.castRingHom ℝ)).eval (-ρ) := by
  rw [Polynomial.eval_eq_sum_range]
  have hterm : ∀ k, (0 : ℝ) ≤ (p.map (Int.castRingHom ℝ)).coeff k * (-ρ) ^ k := by
    intro k
    rw [Polynomial.coeff_map, eq_intCast, neg_pow, show ((-1 : ℝ) ^ k) = (((-1 : ℤ) ^ k : ℤ) : ℝ)
      by push_cast; ring]
    have h1 : (0 : ℝ) ≤ (((-1 : ℤ) ^ k * p.coeff k : ℤ) : ℝ) := by exact_mod_cast hp k
    push_cast at h1 ⊢
    have := pow_pos hρ k
    nlinarith
  by_cases hNd : N < (p.map (Int.castRingHom ℝ)).natDegree + 1
  · have := Finset.single_le_sum (f := fun k => (p.map (Int.castRingHom ℝ)).coeff k * (-ρ) ^ k)
      (fun k _ => hterm k) (Finset.mem_range.mpr hNd)
    rw [Polynomial.coeff_map, eq_intCast, hN.neg_pow] at this
    exact this
  · push_neg at hNd
    have hz : p.coeff N = 0 := by
      have : (p.map (Int.castRingHom ℝ)).coeff N = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Polynomial.coeff_map, eq_intCast] at this
      exact_mod_cast this
    rw [hz]; simp only [Int.cast_zero, zero_mul]
    exact Finset.sum_nonneg (fun k _ => hterm k)

/-- **Central-coefficient bound from one rational evaluation.**  If
`∏|Qᵢ(−ρ)|^wᵢ ≤ (b·ρ)^1000` (checked exactly as `prodBnd fs7 (−ρ) 0`), then
`|[x^N] H_t| ≤ b^N`. -/
theorem sevenKernel_cen_of_check {ρ b : ℚ} (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hcheck : prodBnd fs7 (-ρ) 0 ≤ (b * ρ) ^ 1000) (t : ℕ) :
    |kCen sevenKernel sevenIndex t| ≤ 1 * (b : ℝ) ^ sevenIndex t := by
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hEven : Even (sevenIndex t) := ⟨1000 * t, by rw [sevenIndex]; ring⟩
  have hc0 : (0 : ℝ) ≤ kCen sevenKernel sevenIndex t := by
    have := sevenKernel_altNonneg t (sevenIndex t)
    rw [hEven.neg_one_pow, one_mul] at this
    unfold kCen; exact_mod_cast this
  have h1 := coeff_mul_pow_le_eval_neg (sevenKernel_altNonneg t) hρR hEven
  have h2 : ((sevenKernel t).map (Int.castRingHom ℝ)).eval (-(ρ : ℝ))
      ≤ ((b : ℝ) * ρ) ^ sevenIndex t := by
    refine (le_abs_self _).trans ?_
    rw [abs_sevenKernel_eval]
    have hpt : prodR fs7 (-(ρ : ℝ)) ≤ ((b : ℝ) * ρ) ^ 1000 := by
      have := prodR_le_prodBnd fs7 (-ρ) 0 (x := -(ρ : ℝ)) (by push_cast; simp)
      have h' : ((prodBnd fs7 (-ρ) 0 : ℚ) : ℝ) ≤ (((b * ρ) ^ 1000 : ℚ) : ℝ) := by
        exact_mod_cast hcheck
      push_cast at h'
      linarith
    calc prodR fs7 (-(ρ : ℝ)) ^ (2 * t) ≤ (((b : ℝ) * ρ) ^ 1000) ^ (2 * t) :=
          pow_le_pow_left₀ (prodR_nonneg _ _) hpt _
      _ = ((b : ℝ) * ρ) ^ sevenIndex t := by rw [← pow_mul, sevenIndex]; ring_nf
  rw [abs_of_nonneg hc0, one_mul]
  have h3 : kCen sevenKernel sevenIndex t * (ρ : ℝ) ^ sevenIndex t
      ≤ (b : ℝ) ^ sevenIndex t * (ρ : ℝ) ^ sevenIndex t := by
    unfold kCen; rw [← mul_pow]; exact h1.trans h2
  exact le_of_mul_le_mul_right h3 (pow_pos hρR _)

/-- Partition of `[2,3]` (356 pieces). -/
def breaks23Raw : List (ℕ × ℕ) := [(33, 16), (133, 64), (67, 32), (135, 64), (271, 128), (17, 8), (273, 128), (137, 64), (275, 128), (551, 256), (69, 32), (1105, 512), (553, 256), (1107, 512), (2215, 1024), (277, 128), (2217, 1024), (1109, 512), (2219, 1024), (555, 256), (2221, 1024), (4443, 2048), (1111, 512), (4445, 2048), (2223, 1024), (4447, 2048), (139, 64), (4449, 2048), (2225, 1024), (4451, 2048), (1113, 512), (4453, 2048), (2227, 1024), (4455, 2048), (557, 256), (4457, 2048), (2229, 1024), (4459, 2048), (1115, 512), (2231, 1024), (279, 128), (2233, 1024), (1117, 512), (2235, 1024), (559, 256), (1119, 512), (35, 16), (1121, 512), (561, 256), (281, 128), (141, 64), (283, 128), (567, 256), (71, 32), (1137, 512), (569, 256), (1139, 512), (2279, 1024), (285, 128), (2281, 1024), (1141, 512), (4565, 2048), (2283, 1024), (4567, 2048), (571, 256), (4569, 2048), (2285, 1024), (9141, 4096), (4571, 2048), (9143, 4096), (1143, 512), (9145, 4096), (4573, 2048), (9147, 4096), (2287, 1024), (9149, 4096), (4575, 2048), (9151, 4096), (18303, 8192), (143, 64), (18305, 8192), (9153, 4096), (18307, 8192), (4577, 2048), (18309, 8192), (9155, 4096), (18311, 8192), (2289, 1024), (18313, 8192), (9157, 4096), (18315, 8192), (4579, 2048), (18317, 8192), (9159, 4096), (18319, 8192), (1145, 512), (18321, 8192), (9161, 4096), (18323, 8192), (4581, 2048), (18325, 8192), (9163, 4096), (18327, 8192), (2291, 1024), (18329, 8192), (9165, 4096), (18331, 8192), (4583, 2048), (18333, 8192), (9167, 4096), (18335, 8192), (573, 256), (18337, 8192), (9169, 4096), (18339, 8192), (4585, 2048), (18341, 8192), (9171, 4096), (18343, 8192), (2293, 1024), (18345, 8192), (9173, 4096), (18347, 8192), (4587, 2048), (18349, 8192), (9175, 4096), (1147, 512), (9177, 4096), (4589, 2048), (9179, 4096), (2295, 1024), (9181, 4096), (4591, 2048), (9183, 4096), (287, 128), (9185, 4096), (4593, 2048), (2297, 1024), (4595, 2048), (1149, 512), (4597, 2048), (2299, 1024), (575, 256), (2301, 1024), (1151, 512), (2303, 1024), (9, 4), (1153, 512), (577, 256), (289, 128), (579, 256), (145, 64), (291, 128), (73, 32), (293, 128), (587, 256), (147, 64), (589, 256), (295, 128), (591, 256), (37, 16), (593, 256), (297, 128), (149, 64), (299, 128), (75, 32), (151, 64), (19, 8), (39, 16), (157, 64), (79, 32), (317, 128), (159, 64), (319, 128), (639, 256), (5, 2), (641, 256), (321, 128), (1285, 512), (643, 256), (1287, 512), (161, 64), (2577, 1024), (1289, 512), (2579, 1024), (645, 256), (2581, 1024), (1291, 512), (2583, 1024), (323, 128), (2585, 1024), (5171, 2048), (1293, 512), (5173, 2048), (2587, 1024), (5175, 2048), (647, 256), (5177, 2048), (2589, 1024), (5179, 2048), (1295, 512), (5181, 2048), (2591, 1024), (10365, 4096), (5183, 2048), (10367, 4096), (81, 32), (10369, 4096), (5185, 2048), (10371, 4096), (2593, 1024), (10373, 4096), (5187, 2048), (10375, 4096), (1297, 512), (10377, 4096), (5189, 2048), (10379, 4096), (2595, 1024), (10381, 4096), (5191, 2048), (10383, 4096), (649, 256), (10385, 4096), (5193, 2048), (10387, 4096), (2597, 1024), (20777, 8192), (10389, 4096), (20779, 8192), (5195, 2048), (20781, 8192), (10391, 4096), (20783, 8192), (1299, 512), (20785, 8192), (10393, 4096), (20787, 8192), (5197, 2048), (20789, 8192), (10395, 4096), (20791, 8192), (2599, 1024), (20793, 8192), (10397, 4096), (20795, 8192), (5199, 2048), (20797, 8192), (10399, 4096), (20799, 8192), (325, 128), (20801, 8192), (10401, 4096), (20803, 8192), (5201, 2048), (20805, 8192), (10403, 4096), (20807, 8192), (2601, 1024), (20809, 8192), (10405, 4096), (20811, 8192), (5203, 2048), (20813, 8192), (10407, 4096), (20815, 8192), (1301, 512), (20817, 8192), (10409, 4096), (20819, 8192), (5205, 2048), (20821, 8192), (10411, 4096), (20823, 8192), (2603, 1024), (20825, 8192), (10413, 4096), (20827, 8192), (5207, 2048), (20829, 8192), (10415, 4096), (20831, 8192), (651, 256), (20833, 8192), (10417, 4096), (20835, 8192), (5209, 2048), (20837, 8192), (10419, 4096), (20839, 8192), (2605, 1024), (20841, 8192), (10421, 4096), (5211, 2048), (10423, 4096), (1303, 512), (10425, 4096), (5213, 2048), (10427, 4096), (2607, 1024), (10429, 4096), (5215, 2048), (10431, 4096), (163, 64), (10433, 4096), (5217, 2048), (10435, 4096), (2609, 1024), (10437, 4096), (5219, 2048), (10439, 4096), (1305, 512), (10441, 4096), (5221, 2048), (10443, 4096), (2611, 1024), (5223, 2048), (653, 256), (5225, 2048), (2613, 1024), (5227, 2048), (1307, 512), (5229, 2048), (2615, 1024), (5231, 2048), (327, 128), (5233, 2048), (2617, 1024), (5235, 2048), (1309, 512), (2619, 1024), (655, 256), (2621, 1024), (1311, 512), (2623, 1024), (41, 16), (2625, 1024), (1313, 512), (657, 256), (1315, 512), (329, 128), (1317, 512), (659, 256), (165, 64), (661, 256), (331, 128), (663, 256), (83, 32), (333, 128), (167, 64), (21, 8), (169, 64), (85, 32), (43, 16), (11, 4), (3, 1)]

/-- Partition of `[2,3]` as rationals. -/
def breaks23 : List ℚ := breaks23Raw.map fun p => (p.1 : ℚ) / p.2

/-- Partition of `[3,4]` (103 pieces). -/
def breaks34 : List ℚ := [13/4, 53/16, 107/32, 27/8, 217/64, 109/32, 219/64, 439/128, 55/16, 441/128, 883/256, 221/64, 885/256, 443/128, 887/256, 1775/512, 111/32, 1777/512, 889/256, 1779/512, 445/128, 1781/512, 891/256, 1783/512, 223/64, 1785/512, 893/256, 1787/512, 447/128, 1789/512, 895/256, 1791/512, 7/2, 1793/512, 897/256, 449/128, 899/256, 225/64, 451/128, 113/32, 227/64, 57/16, 457/128, 229/64, 459/128, 115/32, 461/128, 231/64, 29/8, 233/64, 467/128, 117/32, 937/256, 469/128, 939/256, 235/64, 941/256, 1883/512, 471/128, 1885/512, 943/256, 1887/512, 59/16, 945/256, 473/128, 947/256, 237/64, 475/128, 119/32, 239/64, 479/128, 15/4, 961/256, 481/128, 963/256, 241/64, 1929/512, 965/256, 1931/512, 483/128, 1933/512, 967/256, 1935/512, 121/32, 1937/512, 969/256, 1939/512, 485/128, 1941/512, 971/256, 1943/512, 243/64, 973/256, 487/128, 975/256, 61/16, 489/128, 245/64, 123/32, 247/64, 31/8, 63/16, 4/1]


/-- Certificate on `[2,3]`: `∏|Qᵢ(x)|^wᵢ ≤ (0.218·x)^1000`. -/
theorem cert23 : coverOK fs7 1000 (109 / 500) 2 3 breaks23 = true := by native_decide

/-- Certificate on `[3,4]`. -/
theorem cert34 : coverOK fs7 1000 (109 / 500) 3 4 breaks34 = true := by native_decide

/-- Central-coefficient check at `ρ = 141/50`: `∏|Qᵢ(−ρ)|^wᵢ ≤ (18.6·ρ)^1000`. -/
theorem certCen : prodBnd fs7 (-(141 / 50)) 0 ≤ (93 / 5 * (141 / 50)) ^ 1000 := by native_decide

/-- **Leaf (remainder on `[2,3]`), proved by certificate.** `|∫₂³ H_t/x^(N+1)| ≤ 0.218^N`
(sharp rate `e^(−1.52369) = 0.21790`). -/
theorem sevenKernel_rem₁ (t : ℕ) :
    |kInt sevenKernel sevenIndex 2 3 t| ≤ 1 * (109 / 500 : ℝ) ^ sevenIndex t := by
  have := sevenKernel_rem_of_cert cert23 (by norm_num) (by norm_num) (by norm_num) t
  push_cast at this; exact this

/-- **Leaf (remainder on `[3,4]`), proved by certificate.** -/
theorem sevenKernel_rem₂ (t : ℕ) :
    |kInt sevenKernel sevenIndex 3 4 t| ≤ 1 * (109 / 500 : ℝ) ^ sevenIndex t := by
  have := sevenKernel_rem_of_cert cert34 (by norm_num) (by norm_num) (by norm_num) t
  push_cast at this; exact this

/-- **Leaf (central coefficient), proved by certificate.** `|[x^N] H_t| ≤ 18.6^N`
(sharp `e^2.92108 = 18.560`). -/
theorem sevenKernel_cen (t : ℕ) :
    |kCen sevenKernel sevenIndex t| ≤ 1 * (93 / 5 : ℝ) ^ sevenIndex t := by
  have := sevenKernel_cen_of_check (ρ := 141 / 50) (b := 93 / 5) (by norm_num) (by norm_num)
    certCen t
  push_cast at this; exact this

end CollatzMoonshot.FrontA.TwoLog
