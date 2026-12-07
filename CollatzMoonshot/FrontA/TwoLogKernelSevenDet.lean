/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelSevenCert
import CollatzMoonshot.FrontA.TwoLogKernelDet
import CollatzMoonshot.FrontA.TwoLogEnvelope

/-!
# Non-degeneracy of the seven-factor kernel

`kernel_det_ne_zero` reduces `det ≠ 0` to six per-step facts; this module proves all of them for
the seven-factor kernel.

* **Integrals.**  `kInt sevenKernel sevenIndex a b t = J(t) = ∫_a^b g^(2t)/x` with
  `g = ∏|Qᵢ|^wᵢ/x^1000` (`kInt_seven_eq`), so the generic envelope facts of `TwoLogEnvelope`
  apply: positivity from one window with a nonzero Taylor lower bound, factor-16 decay from the
  remainder certificates (`g² ≤ 0.218^2000`), and the **ratio gap** from a `[3,4]` peak
  certificate (`g² ≤ κ = 0.217^2000`) against the `[2,3]` lower steps `2κ·J₁(t) ≤ J₁(t+1)`
  (log-convexity plus the base case `2κ·log(3/2) ≤ J₁(1)`, a 100-piece lower certificate around
  the `[2,3]` peak `x ≈ 2.5402` with margin `9.4×`).
* **Central coefficients.**  `H_t(−x)` has nonnegative coefficients and `H_(t+1) = H_t·H_1`, so
  `c(t+1) ≥ c(t)·c(1)`; and `c(1) ≥ 16` from one explicit convolution term.

Numbers: computed offline in exact rational arithmetic, same definitions.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Polynomial Set

/-! ### The integrals are the generic moments `Jint fs7 1000` -/

theorem sevenKernel_eval_nonneg (t : ℕ) (x : ℝ) :
    0 ≤ ((sevenKernel t).map (Int.castRingHom ℝ)).eval x := by
  have h : ∀ (y : ℝ) (k : ℕ), 0 ≤ y ^ (2 * k * t) := fun y k => by
    rw [show 2 * k * t = 2 * (k * t) by ring, pow_mul]; positivity
  simp only [sevenKernel, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
    Polynomial.eval_pow]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (h _ _) (h _ _)) (h _ _)) (h _ _)) (h _ _)) (h _ _)) (h _ _)

theorem sevenKernel_integrand_eq (t : ℕ) {x : ℝ} (hx : 0 < x) :
    ((sevenKernel t).map (Int.castRingHom ℝ)).eval x / x ^ (sevenIndex t + 1)
      = gK fs7 1000 x ^ (2 * t) / x := by
  have habs := abs_sevenKernel_eval t x
  rw [abs_of_nonneg (sevenKernel_eval_nonneg t x)] at habs
  rw [habs, gK, div_pow, ← pow_mul, show 1000 * (2 * t) = 2000 * t by ring, pow_succ, sevenIndex,
    div_div]

theorem kInt_seven_eq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (t : ℕ) :
    kInt sevenKernel sevenIndex a b t = Jint fs7 1000 a b t := by
  unfold kInt Jint
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le hab] at hx
  exact sevenKernel_integrand_eq t (by linarith [hx.1])

/-! ### Certificates -/

/-- `[3,4]` partition at `A = 217/1000` (277 pieces). -/
def breaks34κRaw : List (ℕ × ℕ) := [(13, 4), (53, 16), (107, 32), (27, 8), (217, 64), (109, 32), (437, 128), (219, 64), (439, 128), (55, 16), (881, 256), (441, 128), (883, 256), (1767, 512), (221, 64), (1769, 512), (885, 256), (1771, 512), (443, 128), (3545, 1024), (1773, 512), (3547, 1024), (887, 256), (3549, 1024), (1775, 512), (3551, 1024), (111, 32), (7105, 2048), (3553, 1024), (7107, 2048), (1777, 512), (7109, 2048), (3555, 1024), (7111, 2048), (889, 256), (7113, 2048), (3557, 1024), (7115, 2048), (1779, 512), (7117, 2048), (14235, 4096), (3559, 1024), (14237, 4096), (7119, 2048), (14239, 4096), (445, 128), (14241, 4096), (7121, 2048), (14243, 4096), (3561, 1024), (14245, 4096), (7123, 2048), (14247, 4096), (1781, 512), (14249, 4096), (7125, 2048), (14251, 4096), (3563, 1024), (14253, 4096), (7127, 2048), (14255, 4096), (891, 256), (14257, 4096), (7129, 2048), (28517, 8192), (14259, 4096), (28519, 8192), (3565, 1024), (28521, 8192), (14261, 4096), (28523, 8192), (7131, 2048), (28525, 8192), (14263, 4096), (28527, 8192), (1783, 512), (28529, 8192), (14265, 4096), (28531, 8192), (7133, 2048), (28533, 8192), (14267, 4096), (28535, 8192), (3567, 1024), (28537, 8192), (14269, 4096), (28539, 8192), (7135, 2048), (28541, 8192), (14271, 4096), (28543, 8192), (223, 64), (28545, 8192), (14273, 4096), (28547, 8192), (7137, 2048), (28549, 8192), (14275, 4096), (28551, 8192), (3569, 1024), (28553, 8192), (14277, 4096), (28555, 8192), (7139, 2048), (28557, 8192), (14279, 4096), (1785, 512), (14281, 4096), (7141, 2048), (14283, 4096), (3571, 1024), (14285, 4096), (7143, 2048), (14287, 4096), (893, 256), (14289, 4096), (7145, 2048), (14291, 4096), (3573, 1024), (14293, 4096), (7147, 2048), (14295, 4096), (1787, 512), (14297, 4096), (7149, 2048), (14299, 4096), (3575, 1024), (14301, 4096), (7151, 2048), (14303, 4096), (447, 128), (7153, 2048), (3577, 1024), (7155, 2048), (1789, 512), (7157, 2048), (3579, 1024), (7159, 2048), (895, 256), (7161, 2048), (3581, 1024), (1791, 512), (3583, 1024), (7, 2), (3585, 1024), (1793, 512), (3587, 1024), (897, 256), (1795, 512), (449, 128), (1797, 512), (899, 256), (225, 64), (901, 256), (451, 128), (113, 32), (453, 128), (227, 64), (57, 16), (457, 128), (229, 64), (459, 128), (919, 256), (115, 32), (461, 128), (231, 64), (29, 8), (233, 64), (467, 128), (935, 256), (117, 32), (937, 256), (469, 128), (1877, 512), (939, 256), (1879, 512), (235, 64), (1881, 512), (3763, 1024), (941, 256), (3765, 1024), (1883, 512), (3767, 1024), (471, 128), (3769, 1024), (1885, 512), (3771, 1024), (943, 256), (3773, 1024), (1887, 512), (3775, 1024), (59, 16), (1889, 512), (945, 256), (1891, 512), (473, 128), (1893, 512), (947, 256), (237, 64), (949, 256), (475, 128), (119, 32), (239, 64), (479, 128), (15, 4), (961, 256), (481, 128), (1925, 512), (963, 256), (1927, 512), (3855, 1024), (241, 64), (3857, 1024), (1929, 512), (3859, 1024), (965, 256), (3861, 1024), (1931, 512), (7725, 2048), (3863, 1024), (7727, 2048), (483, 128), (7729, 2048), (3865, 1024), (7731, 2048), (1933, 512), (7733, 2048), (3867, 1024), (7735, 2048), (967, 256), (7737, 2048), (3869, 1024), (7739, 2048), (1935, 512), (7741, 2048), (3871, 1024), (7743, 2048), (121, 32), (7745, 2048), (3873, 1024), (7747, 2048), (1937, 512), (7749, 2048), (3875, 1024), (7751, 2048), (969, 256), (7753, 2048), (3877, 1024), (7755, 2048), (1939, 512), (7757, 2048), (3879, 1024), (7759, 2048), (485, 128), (3881, 1024), (1941, 512), (3883, 1024), (971, 256), (3885, 1024), (1943, 512), (3887, 1024), (243, 64), (1945, 512), (973, 256), (1947, 512), (487, 128), (975, 256), (61, 16), (977, 256), (489, 128), (245, 64), (491, 128), (123, 32), (247, 64), (31, 8), (63, 16), (4, 1)]

/-- The `[3,4]` partition at `A = 217/1000` as rationals. -/
def breaks34κ : List ℚ := breaks34κRaw.map fun p => (p.1 : ℚ) / p.2

/-- Lower certificate on `[2,3]`: start `3169/1250`, pieces `(right end, weight)`. -/
def low23Raw : List (ℕ × ℕ × ℕ) := [(25353, 10000, 74577), (12677, 5000, 75608), (5071, 2000, 76631), (6339, 2500, 77647), (25357, 10000, 78654), (12679, 5000, 79651), (25359, 10000, 80638), (317, 125, 81614), (25361, 10000, 82579), (12681, 5000, 83531), (25363, 10000, 84471), (6341, 2500, 85397), (5073, 2000, 86309), (12683, 5000, 87206), (25367, 10000, 88088), (3171, 1250, 88953), (25369, 10000, 89802), (2537, 1000, 90634), (25371, 10000, 91447), (6343, 2500, 92243), (25373, 10000, 93019), (12687, 5000, 93775), (203, 80, 94511), (1586, 625, 95227), (25377, 10000, 95921), (12689, 5000, 96593), (25379, 10000, 97243), (1269, 500, 97870), (25381, 10000, 98473), (12691, 5000, 99053), (25383, 10000, 99609), (3173, 1250, 100140), (5077, 2000, 100645), (12693, 5000, 101126), (25387, 10000, 101580), (6347, 2500, 102009), (25389, 10000, 102411), (2539, 1000, 102786), (25391, 10000, 103134), (1587, 625, 103455), (25393, 10000, 103748), (12697, 5000, 104014), (5079, 2000, 104251), (6349, 2500, 104461), (25397, 10000, 104642), (12699, 5000, 104794), (25399, 10000, 104918), (127, 50, 105014), (25401, 10000, 105080), (12701, 5000, 105119), (25403, 10000, 105128), (6351, 2500, 105109), (5081, 2000, 105061), (12703, 5000, 104984), (25407, 10000, 104879), (1588, 625, 104746), (25409, 10000, 104584), (2541, 1000, 104394), (25411, 10000, 104176), (6353, 2500, 103931), (25413, 10000, 103657), (12707, 5000, 103357), (5083, 2000, 103030), (3177, 1250, 102676), (25417, 10000, 102295), (12709, 5000, 101888), (25419, 10000, 101456), (1271, 500, 100998), (25421, 10000, 100515), (12711, 5000, 100008), (25423, 10000, 99476), (1589, 625, 98921), (1017, 400, 98342), (12713, 5000, 97740), (25427, 10000, 97116), (6357, 2500, 96470), (25429, 10000, 95803), (2543, 1000, 95115), (25431, 10000, 94407), (3179, 1250, 93678), (25433, 10000, 92931), (12717, 5000, 92165), (5087, 2000, 91381), (6359, 2500, 90579), (25437, 10000, 89761), (12719, 5000, 88926), (25439, 10000, 88076), (318, 125, 87211), (25441, 10000, 86331), (12721, 5000, 85437), (25443, 10000, 84530), (6361, 2500, 83611), (5089, 2000, 82680), (12723, 5000, 81737), (25447, 10000, 80784), (3181, 1250, 79821), (25449, 10000, 78849), (509, 200, 77868), (25451, 10000, 76879), (6363, 2500, 75882)]

/-- The lower certificate as `(right end, weight)` pairs. -/
def low23 : List (ℚ × ℕ) := low23Raw.map fun p => ((p.1 : ℚ) / p.2.1, p.2.2)


/-- Upper certificate on `[3,4]` at `A = 0.217` (peak `e^(−1.52828) = 0.21691`). -/
theorem cert34κ : coverOK fs7 1000 (217 / 1000) 3 4 breaks34κ = true := by native_decide

/-- Lower certificate on `[2.5352, 2.5452]`: `Σ nₖ·κ/10⁶ ≤ ∫ g²/x`. -/
theorem lowCert23 :
    lowCert fs7 1000 1 ((217 / 1000) ^ 2000 / 10 ^ 6) (3169 / 1250) low23 = true := by
  native_decide

theorem lowCount23 : 10 ^ 6 ≤ lowCount low23 := by native_decide

theorem chainEnd23 : chainEnd (3169 / 1250) low23 ≤ 3 := by native_decide

/-- A window on `[2,3]` where no factor vanishes. -/
theorem win23 :
    0 < prodLow fs7 ((25402 / 10000 + 25403 / 10000) / 2) ((25403 / 10000 - 25402 / 10000) / 2) := by
  native_decide

/-- A window on `[3,4]` where no factor vanishes. -/
theorem win34 :
    0 < prodLow fs7 ((34835 / 10000 + 34836 / 10000) / 2) ((34836 / 10000 - 34835 / 10000) / 2) := by
  native_decide

/-- `κ = 0.217^2000`, the `[3,4]` step bound. -/
noncomputable def κ7 : ℝ := (((217 / 1000 : ℚ) ^ 2000 : ℚ) : ℝ)

theorem κ7_pos : 0 < κ7 := by unfold κ7; positivity

/-! ### Positivity and decay of the integrals -/

theorem sevenKernel_I₁_pos (t : ℕ) : 0 < kInt sevenKernel sevenIndex 2 3 t := by
  rw [kInt_seven_eq 2 3 (by norm_num) (by norm_num) t]
  exact Jint_pos_of_window fs7 1000 (u := 25402 / 10000) (v := 25403 / 10000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) win23 t

theorem sevenKernel_I₂_pos (t : ℕ) : 0 < kInt sevenKernel sevenIndex 3 4 t := by
  rw [kInt_seven_eq 3 4 (by norm_num) (by norm_num) t]
  exact Jint_pos_of_window fs7 1000 (u := 34835 / 10000) (v := 34836 / 10000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) win34 t

/-- `16·(0.218^1000)² ≤ 1`. -/
theorem sixteen_rem_sq_le : 16 * (((109 / 500 : ℚ) : ℝ) ^ 1000) ^ 2 ≤ 1 := by
  have hX0 : (0 : ℝ) ≤ ((109 / 500 : ℚ) : ℝ) := by norm_num
  have hX1 : ((109 / 500 : ℚ) : ℝ) ≤ 1 := by norm_num
  have h2 : ((109 / 500 : ℚ) : ℝ) ^ 2 ≤ 1 / 16 := by norm_num
  generalize ((109 / 500 : ℚ) : ℝ) = X at hX0 hX1 h2 ⊢
  have h : (X ^ 1000) ^ 2 ≤ X ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hX0 hX1 (by norm_num)
  linarith

theorem Jint_seven_decay {lo hi : ℚ} {l : List ℚ}
    (hcert : coverOK fs7 1000 (109 / 500) lo hi l = true) (hlo : (1 : ℝ) ≤ lo)
    (hlohi : (lo : ℝ) ≤ hi) (t : ℕ) :
    16 * Jint fs7 1000 lo hi (t + 1) ≤ Jint fs7 1000 lo hi t := by
  have h := Jint_step_le fs7 1000 (by linarith) hlohi (gK_sq_le_of_cover hcert hlo) t
  have h0 := Jint_nonneg fs7 1000 (by linarith : (0 : ℝ) < lo) hlohi t
  have hs := sixteen_rem_sq_le
  generalize ((((109 / 500 : ℚ) : ℝ)) ^ 1000) ^ 2 = κ at h hs
  nlinarith [mul_le_mul_of_nonneg_right hs h0]

theorem sevenKernel_I₁_decay (t : ℕ) :
    16 * kInt sevenKernel sevenIndex 2 3 (t + 1) ≤ kInt sevenKernel sevenIndex 2 3 t := by
  rw [kInt_seven_eq 2 3 (by norm_num) (by norm_num), kInt_seven_eq 2 3 (by norm_num) (by norm_num)]
  have := Jint_seven_decay cert23 (by norm_num) (by norm_num) t
  simpa using this

theorem sevenKernel_I₂_decay (t : ℕ) :
    16 * kInt sevenKernel sevenIndex 3 4 (t + 1) ≤ kInt sevenKernel sevenIndex 3 4 t := by
  rw [kInt_seven_eq 3 4 (by norm_num) (by norm_num), kInt_seven_eq 3 4 (by norm_num) (by norm_num)]
  have := Jint_seven_decay cert34 (by norm_num) (by norm_num) t
  simpa using this

/-! ### The ratio gap -/

/-- `[3,4]` peak step: `J₂(t+1) ≤ κ·J₂(t)`. -/
theorem sevenKernel_J₂_peak (t : ℕ) :
    Jint fs7 1000 3 4 (t + 1) ≤ κ7 * Jint fs7 1000 3 4 t := by
  have hb := gK_sq_le_of_cover cert34κ (by norm_num)
  have hκ : ((((217 / 1000 : ℚ) : ℝ)) ^ 1000) ^ 2 = κ7 := by unfold κ7; push_cast; ring
  rw [hκ] at hb
  have := Jint_step_le fs7 1000 (a := ((3 : ℚ) : ℝ)) (b := ((4 : ℚ) : ℝ)) (by norm_num)
    (by norm_num) hb t
  simpa using this

/-- Base case `2κ·J₁(0) ≤ J₁(1)`: `J₁(0) = log(3/2) ≤ 1/2` and the lower certificate. -/
theorem sevenKernel_J₁_base : 2 * κ7 * Jint fs7 1000 2 3 0 ≤ Jint fs7 1000 2 3 1 := by
  rw [Jint_zero fs7 1000 (by norm_num) (by norm_num)]
  have hlow := Jint_ge_lowCert fs7 1000 1 (a := 2) (b := 3) (by norm_num) (by norm_num)
    (by exact_mod_cast chainEnd23) lowCert23
  have hcast : ((((217 / 1000 : ℚ) ^ 2000 / 10 ^ 6 : ℚ)) : ℝ) = κ7 / 10 ^ 6 := by
    unfold κ7; push_cast; ring
  rw [hcast] at hlow
  have hcnt : (10 ^ 6 : ℝ) ≤ (lowCount low23 : ℝ) := by exact_mod_cast lowCount23
  have hlog : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
  have hκ := κ7_pos
  have h1 : κ7 / 10 ^ 6 * 10 ^ 6 ≤ κ7 / 10 ^ 6 * (lowCount low23 : ℝ) :=
    mul_le_mul_of_nonneg_left hcnt (by positivity)
  have h2 : 2 * κ7 * Real.log (3 / 2) ≤ 2 * κ7 * (1 / 2) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have h3 : κ7 / 10 ^ 6 * 10 ^ 6 = κ7 := by field_simp
  linarith

/-- `[2,3]` lower steps `2κ·J₁(t) ≤ J₁(t+1)`, all `t`. -/
theorem sevenKernel_J₁_lower (t : ℕ) :
    2 * κ7 * Jint fs7 1000 2 3 t ≤ Jint fs7 1000 2 3 (t + 1) :=
  (Jint_lower_step fs7 1000 (a := 2) (b := 3) (by norm_num) (by norm_num)
    (mul_pos two_pos κ7_pos)
    (Jint_pos_of_window fs7 1000 (u := 25402 / 10000) (v := 25403 / 10000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) win23 0)
    sevenKernel_J₁_base t).2

/-- **Leaf (ratio gap), proved.**  `I₁` decays strictly slower than `I₂`. -/
theorem sevenKernel_ratio_gap (t : ℕ) :
    2 * (kInt sevenKernel sevenIndex 2 3 t * kInt sevenKernel sevenIndex 3 4 (t + 1))
      ≤ kInt sevenKernel sevenIndex 2 3 (t + 1) * kInt sevenKernel sevenIndex 3 4 t := by
  simp only [kInt_seven_eq 2 3 (by norm_num) (by norm_num),
    kInt_seven_eq 3 4 (by norm_num) (by norm_num)]
  exact rhinLite_ratio_gap_of_step_bounds (Jint_nonneg fs7 1000 (by norm_num) (by norm_num) t)
    (Jint_nonneg fs7 1000 (by norm_num) (by norm_num) t) (sevenKernel_J₂_peak t)
    (sevenKernel_J₁_lower t)

/-! ### Central coefficients: alternating-sign convolution -/

/-- The alternating coefficient `(−1)^k·[x^k]p`. -/
def altC (p : ℤ[X]) (k : ℕ) : ℤ := (-1) ^ k * p.coeff k

theorem altC_mul_ge {p q : ℤ[X]} (hp : AltNonneg p) (hq : AltNonneg q) (i j : ℕ) :
    altC p i * altC q j ≤ altC (p * q) (i + j) := by
  unfold altC
  rw [Polynomial.coeff_mul, Finset.mul_sum]
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (i + j),
      0 ≤ (-1 : ℤ) ^ (i + j) * (p.coeff x.1 * q.coeff x.2) := by
    intro x hx
    have hk : x.1 + x.2 = i + j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have e : (-1 : ℤ) ^ (i + j) * (p.coeff x.1 * q.coeff x.2)
        = ((-1 : ℤ) ^ x.1 * p.coeff x.1) * ((-1 : ℤ) ^ x.2 * q.coeff x.2) := by
      rw [← hk, pow_add]; ring
    rw [e]; exact mul_nonneg (hp x.1) (hq x.2)
  have hs := Finset.single_le_sum hterm hmem
  calc (-1 : ℤ) ^ i * p.coeff i * ((-1) ^ j * q.coeff j)
      = (-1 : ℤ) ^ (i + j) * (p.coeff i * q.coeff j) := by rw [pow_add]; ring
    _ ≤ _ := hs

theorem altC_mul_ge' {p q : ℤ[X]} (hp : AltNonneg p) (hq : AltNonneg q) {i j : ℕ} {a b : ℤ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ altC p i) (hb : b ≤ altC q j) :
    a * b ≤ altC (p * q) (i + j) :=
  (mul_le_mul ha hb hb0 (ha0.trans ha)).trans (altC_mul_ge hp hq i j)

theorem altC_pow_ge {p : ℤ[X]} (hp : AltNonneg p) (k : ℕ) :
    ∀ n, (altC p k) ^ n ≤ altC (p ^ n) (n * k)
  | 0 => by simp [altC]
  | n + 1 => by
    have ih := altC_pow_ge hp k n
    have h1 := altC_mul_ge (AltNonneg.pow hp n) hp (n * k) k
    rw [pow_succ, pow_succ, show (n + 1) * k = n * k + k by ring]
    have h0 : 0 ≤ altC p k := hp k
    calc altC p k ^ n * altC p k ≤ altC (p ^ n) (n * k) * altC p k :=
          mul_le_mul_of_nonneg_right ih h0
      _ ≤ altC (p ^ n * p) (n * k + k) := h1

theorem altC_of_deg2 {p : ℤ[X]} (a b c : ℤ) (hp : p = C a * X ^ 2 + C b * X + C c) :
    altC p 0 = c ∧ altC p 1 = -b ∧ altC p 2 = a := by
  subst hp
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [altC]
     rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
       Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
     simp)

theorem sevenKernel_succ (t : ℕ) : sevenKernel (t + 1) = sevenKernel t * sevenKernel 1 := by
  simp only [sevenKernel, mul_add, mul_one, pow_add]; ring

theorem sixteen_le_mul {x y : ℤ} (hx : 16 ≤ x) (hy : 1 ≤ y) : 16 ≤ x * y := by nlinarith

/-- `c(1) ≥ 16`, from the single convolution term with indices
`(1386, 226, 0, 132, 116, 140, 0, 0)` on `((Q₁²)^693, (Q₄²)^113, (Q₄²)^35, Q₅^66, Q₆^58, Q₇^70,
(Q₂²)^511, (Q₃²)^454)`. -/
theorem sevenKernel_cen_one : 16 ≤ altC (sevenKernel 1) 2000 := by
  have e1 : rhinLiteQ1 ^ 2 = C 1 * X ^ 2 + C (-6) * X + C 9 := by simp [rhinLiteQ1]; ring
  have e2 : rhinLiteQ2 ^ 2 = C 1 * X ^ 2 + C (-4) * X + C 4 := by simp [rhinLiteQ2]; ring
  have e3 : rhinLiteQ3 ^ 2 = C 1 * X ^ 2 + C (-8) * X + C 16 := by simp [rhinLiteQ3]; ring
  have e4 : rhinLiteQ4 ^ 2 = C 25 * X ^ 2 + C (-120) * X + C 144 := by simp [rhinLiteQ4]; ring
  have e5 : rhinLiteQ5 = C 17 * X ^ 2 + C (-102) * X + C 144 := by simp [rhinLiteQ5]; ring
  have e6 : rhinLiteQ6 = C 19 * X ^ 2 + C (-108) * X + C 144 := by simp [rhinLiteQ6]; ring
  have e7 : kQ7 = C 6 * X ^ 2 + C (-35) * X + C 48 := by simp [kQ7]; ring
  have s1 := altNonneg_of_deg2 1 (-6) 9 e1 (by norm_num) (by norm_num) (by norm_num)
  have s2 := altNonneg_of_deg2 1 (-4) 4 e2 (by norm_num) (by norm_num) (by norm_num)
  have s3 := altNonneg_of_deg2 1 (-8) 16 e3 (by norm_num) (by norm_num) (by norm_num)
  have s4 := altNonneg_of_deg2 25 (-120) 144 e4 (by norm_num) (by norm_num) (by norm_num)
  have s5 := altNonneg_of_deg2 17 (-102) 144 e5 (by norm_num) (by norm_num) (by norm_num)
  have s6 := altNonneg_of_deg2 19 (-108) 144 e6 (by norm_num) (by norm_num) (by norm_num)
  have s7 := altNonneg_of_deg2 6 (-35) 48 e7 (by norm_num) (by norm_num) (by norm_num)
  have b1 : (1 : ℤ) ^ 693 ≤ altC ((rhinLiteQ1 ^ 2) ^ 693) (693 * 2) := by
    have := altC_pow_ge s1 2 693; rwa [(altC_of_deg2 1 (-6) 9 e1).2.2] at this
  have b4t : (25 : ℤ) ^ 113 ≤ altC ((rhinLiteQ4 ^ 2) ^ 113) (113 * 2) := by
    have := altC_pow_ge s4 2 113; rwa [(altC_of_deg2 25 (-120) 144 e4).2.2] at this
  have b4b : (144 : ℤ) ^ 35 ≤ altC ((rhinLiteQ4 ^ 2) ^ 35) (35 * 0) := by
    have := altC_pow_ge s4 0 35; rwa [(altC_of_deg2 25 (-120) 144 e4).1] at this
  have b5 : (17 : ℤ) ^ 66 ≤ altC (rhinLiteQ5 ^ 66) (66 * 2) := by
    have := altC_pow_ge s5 2 66; rwa [(altC_of_deg2 17 (-102) 144 e5).2.2] at this
  have b6 : (19 : ℤ) ^ 58 ≤ altC (rhinLiteQ6 ^ 58) (58 * 2) := by
    have := altC_pow_ge s6 2 58; rwa [(altC_of_deg2 19 (-108) 144 e6).2.2] at this
  have b7 : (6 : ℤ) ^ 70 ≤ altC (kQ7 ^ 70) (70 * 2) := by
    have := altC_pow_ge s7 2 70; rwa [(altC_of_deg2 6 (-35) 48 e7).2.2] at this
  have b2 : (4 : ℤ) ^ 511 ≤ altC ((rhinLiteQ2 ^ 2) ^ 511) (511 * 0) := by
    have := altC_pow_ge s2 0 511; rwa [(altC_of_deg2 1 (-4) 4 e2).1] at this
  have b3 : (16 : ℤ) ^ 454 ≤ altC ((rhinLiteQ3 ^ 2) ^ 454) (454 * 0) := by
    have := altC_pow_ge s3 0 454; rwa [(altC_of_deg2 1 (-8) 16 e3).1] at this
  have c1 := altC_mul_ge' (s1.pow 693) (s4.pow 113) (by positivity) (by positivity) b1 b4t
  have c2 := altC_mul_ge' ((s1.pow 693).mul (s4.pow 113)) (s4.pow 35) (by positivity)
    (by positivity) c1 b4b
  have c3 := altC_mul_ge' (((s1.pow 693).mul (s4.pow 113)).mul (s4.pow 35)) (s5.pow 66)
    (by positivity) (by positivity) c2 b5
  have c4 := altC_mul_ge' ((((s1.pow 693).mul (s4.pow 113)).mul (s4.pow 35)).mul (s5.pow 66))
    (s6.pow 58) (by positivity) (by positivity) c3 b6
  have c5 := altC_mul_ge'
    (((((s1.pow 693).mul (s4.pow 113)).mul (s4.pow 35)).mul (s5.pow 66)).mul (s6.pow 58))
    (s7.pow 70) (by positivity) (by positivity) c4 b7
  have c6 := altC_mul_ge'
    ((((((s1.pow 693).mul (s4.pow 113)).mul (s4.pow 35)).mul (s5.pow 66)).mul (s6.pow 58)).mul
      (s7.pow 70))
    (s2.pow 511) (by positivity) (by positivity) c5 b2
  have c7 := altC_mul_ge'
    (((((((s1.pow 693).mul (s4.pow 113)).mul (s4.pow 35)).mul (s5.pow 66)).mul (s6.pow 58)).mul
      (s7.pow 70)).mul (s2.pow 511))
    (s3.pow 454) (by positivity) (by positivity) c6 b3
  have hpoly : sevenKernel 1 = (rhinLiteQ1 ^ 2) ^ 693 * (rhinLiteQ4 ^ 2) ^ 113
      * (rhinLiteQ4 ^ 2) ^ 35 * rhinLiteQ5 ^ 66 * rhinLiteQ6 ^ 58 * kQ7 ^ 70
      * (rhinLiteQ2 ^ 2) ^ 511 * (rhinLiteQ3 ^ 2) ^ 454 := by
    simp only [sevenKernel, kw1, kw2, kw3, kw4, kw5, kw6, kw7]; ring
  have hidx : 693 * 2 + 113 * 2 + 35 * 0 + 66 * 2 + 58 * 2 + 70 * 2 + 511 * 0 + 454 * 0 = 2000 := by
    norm_num
  rw [hpoly, ← hidx]
  refine le_trans ?_ c7
  have step : ∀ x y : ℤ, 16 ≤ x → 1 ≤ y → 16 ≤ x * y := fun x y hx hy => sixteen_le_mul hx hy
  have h12 : (16 : ℤ) ≤ 1 ^ 693 * 25 ^ 113 := by
    rw [one_pow, one_mul]
    exact le_trans (by norm_num : (16 : ℤ) ≤ 25) (le_self_pow₀ (by norm_num) (by norm_num))
  exact step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (step _ _ h12
    (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num))

theorem kCen_seven_eq (t : ℕ) :
    kCen sevenKernel sevenIndex t = (altC (sevenKernel t) (2000 * t) : ℝ) := by
  unfold kCen altC sevenIndex
  rw [show 2000 * t = 2 * (1000 * t) by ring, pow_mul]
  simp

/-- **Leaf (central growth), proved.** `16·c(t) ≤ c(t+1)`. -/
theorem sevenKernel_cen_growth (t : ℕ) :
    16 * kCen sevenKernel sevenIndex t ≤ kCen sevenKernel sevenIndex (t + 1) := by
  rw [kCen_seven_eq, kCen_seven_eq]
  have hA := sevenKernel_altNonneg t
  have hB := sevenKernel_altNonneg 1
  have h1 := altC_mul_ge hA hB (2000 * t) 2000
  rw [← sevenKernel_succ, show 2000 * t + 2000 = 2000 * (t + 1) by ring] at h1
  have h0 : 0 ≤ altC (sevenKernel t) (2000 * t) := hA _
  have h16 := sevenKernel_cen_one
  have : 16 * altC (sevenKernel t) (2000 * t) ≤ altC (sevenKernel (t + 1)) (2000 * (t + 1)) := by
    nlinarith
  exact_mod_cast this

/-- **Leaf (central positivity), proved.** -/
theorem sevenKernel_cen_pos (t : ℕ) : 0 < kCen sevenKernel sevenIndex t := by
  induction t with
  | zero =>
    rw [kCen_seven_eq]
    have : sevenKernel 0 = 1 := by simp [sevenKernel]
    rw [this]; simp [altC]
  | succ n ih => have := sevenKernel_cen_growth n; linarith

/-! ### Assembly -/

/-- **Non-degeneracy of the seven-factor kernel, proved.** -/
theorem sevenKernel_det (t₀ : ℕ) : (kMatrix sevenKernel sevenIndex t₀).det ≠ 0 :=
  kernel_det_ne_zero sevenKernel sevenIndex sevenKernel_cen_pos sevenKernel_I₁_pos
    sevenKernel_I₂_pos sevenKernel_I₁_decay sevenKernel_I₂_decay sevenKernel_cen_growth
    sevenKernel_ratio_gap t₀

end CollatzMoonshot.FrontA.TwoLog
