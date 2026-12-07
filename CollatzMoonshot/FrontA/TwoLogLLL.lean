/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogLatticeWide

/-!
# Lattice certificates computed inside the check

For thresholds like `10^34500` the de Weger step needs `log 2`, `log 3` to ~`10^5` digits and a
reduced basis with ~`3.5·10^4`-digit entries.  Writing that data into the source is pointless:
the reduction itself is a *total* Lean function (`lll3`, integral LLL after Cohen, Algorithm
2.6.7, with fuel) and the certificate is `mkLat e X f lo₂ lo₃`, whose basis change is
`lll3 …` and whose inverse is the adjugate (`adjT`).  Soundness never depends on the reduction:
`LatG.check` verifies `U·Vᵀ = I`, the `LDLᵀ` pivots and the final inequality exactly.

* `serLo`, `serHi`: fixed-point bounds for `Σ_{i<n} x^(i+1)/(i+1)`, `x = p/q`, by the
  recurrences `T ↦ ⌊Tp/q⌋`, `T ↦ ⌈Tp/q⌉` (linear-time steps); `serLo_le`, `le_serHi`;
* `neg_log_mem_fix`: certified brackets for `−log(1 − p/q)` with denominator `M`.
-/

namespace CollatzMoonshot.FrontA.TwoLog

open Real Finset

/-! ### Fixed-point series -/

/-- Lower recurrence: state `(i, T, S)` with `T ≤ M x^(i+1)`, `S ≤ M Σ_{j<i} x^(j+1)/(j+1)`. -/
def serLoAux (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, S => S
  | k + 1, i, T, S => serLoAux p q k (i + 1) (T * p / q) (S + T / (i + 1))

/-- Upper recurrence. -/
def serHiAux (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, S => S
  | k + 1, i, T, S => serHiAux p q k (i + 1) ((T * p + q - 1) / q) (S + T / (i + 1) + 1)

def serLo (p q M n : ℕ) : ℕ := serLoAux p q n 0 (M * p / q) 0

def serHi (p q M n : ℕ) : ℕ := serHiAux p q n 0 ((M * p + q - 1) / q) 0

theorem nat_ceil_div_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := a + b - 1) hb
  have h' : a ≤ (a + b - 1) / b * b := by
    generalize (a + b - 1) / b * b = m at h
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast h'

theorem nat_div_add_one_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have h := Nat.lt_div_mul_add (a := a) hb
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h
  nlinarith

theorem serLoAux_le (p q M : ℕ) (hq : 0 < q) :
    ∀ k i T S : ℕ, (T : ℝ) ≤ M * ((p : ℝ) / q) ^ (i + 1) →
      (S : ℝ) ≤ M * ∑ j ∈ range i, ((p : ℝ) / q) ^ (j + 1) / (j + 1) →
      (serLoAux p q k i T S : ℝ) ≤ M * ∑ j ∈ range (i + k), ((p : ℝ) / q) ^ (j + 1) / (j + 1) := by
  intro k
  induction k with
  | zero => intro i T S _ hS; simpa [serLoAux] using hS
  | succ k ih =>
    intro i T S hT hS
    simp only [serLoAux]
    rw [show i + (k + 1) = (i + 1) + k by ring]
    apply ih
    · have h1 : ((T * p / q : ℕ) : ℝ) ≤ ((T * p : ℕ) : ℝ) / q := Nat.cast_div_le
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have hp' : (0 : ℝ) ≤ p := by positivity
      calc ((T * p / q : ℕ) : ℝ) ≤ (T : ℝ) * p / q := by push_cast at h1; exact h1
        _ ≤ (M * ((p : ℝ) / q) ^ (i + 1)) * p / q := by
          apply div_le_div_of_nonneg_right _ hq'.le
          exact mul_le_mul_of_nonneg_right hT hp'
        _ = M * ((p : ℝ) / q) ^ (i + 1 + 1) := by rw [pow_succ]; ring
    · rw [Finset.sum_range_succ, mul_add]
      have h1 : ((T / (i + 1) : ℕ) : ℝ) ≤ (T : ℝ) / ((i + 1 : ℕ) : ℝ) := Nat.cast_div_le
      have hi : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
      have h2 : (T : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ M * (((p : ℝ) / q) ^ (i + 1) / (i + 1)) := by
        rw [div_le_iff₀ hi]; push_cast
        have : (M : ℝ) * (((p : ℝ) / q) ^ (i + 1) / (i + 1)) * (i + 1)
            = M * ((p : ℝ) / q) ^ (i + 1) := by field_simp
        rw [this]; exact hT
      push_cast at h1 h2 ⊢
      linarith

theorem le_serHiAux (p q M : ℕ) (hq : 0 < q) :
    ∀ k i T S : ℕ, (M : ℝ) * ((p : ℝ) / q) ^ (i + 1) ≤ T →
      (M : ℝ) * ∑ j ∈ range i, ((p : ℝ) / q) ^ (j + 1) / (j + 1) ≤ S →
      (M : ℝ) * ∑ j ∈ range (i + k), ((p : ℝ) / q) ^ (j + 1) / (j + 1) ≤ serHiAux p q k i T S := by
  intro k
  induction k with
  | zero => intro i T S _ hS; simpa [serHiAux] using hS
  | succ k ih =>
    intro i T S hT hS
    simp only [serHiAux]
    rw [show i + (k + 1) = (i + 1) + k by ring]
    apply ih
    · have h1 := nat_ceil_div_ge (T * p) q hq
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have hp' : (0 : ℝ) ≤ p := by positivity
      calc (M : ℝ) * ((p : ℝ) / q) ^ (i + 1 + 1) = (M * ((p : ℝ) / q) ^ (i + 1)) * p / q := by
            rw [pow_succ]; ring
        _ ≤ (T : ℝ) * p / q := by
          apply div_le_div_of_nonneg_right _ hq'.le
          exact mul_le_mul_of_nonneg_right hT hp'
        _ ≤ (((T * p + q - 1) / q : ℕ) : ℝ) := by push_cast at h1; exact h1
    · rw [Finset.sum_range_succ, mul_add]
      have h1 := nat_div_add_one_ge T (i + 1) (by omega)
      have hi : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
      have h2 : (M : ℝ) * (((p : ℝ) / q) ^ (i + 1) / (i + 1)) ≤ (T : ℝ) / ((i + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hi]; push_cast
        have : (M : ℝ) * (((p : ℝ) / q) ^ (i + 1) / (i + 1)) * (i + 1)
            = M * ((p : ℝ) / q) ^ (i + 1) := by field_simp
        rw [this]; exact hT
      push_cast at h1 h2 ⊢
      linarith

theorem serLo_le (p q M n : ℕ) (hq : 0 < q) :
    (serLo p q M n : ℝ) ≤ M * ∑ j ∈ range n, ((p : ℝ) / q) ^ (j + 1) / (j + 1) := by
  have h := serLoAux_le p q M hq n 0 (M * p / q) 0 (by
    have h1 : ((M * p / q : ℕ) : ℝ) ≤ ((M * p : ℕ) : ℝ) / q := Nat.cast_div_le
    push_cast at h1; rw [zero_add, pow_one, ← mul_div_assoc]; exact h1) (by simp)
  simpa [serLo] using h

theorem le_serHi (p q M n : ℕ) (hq : 0 < q) :
    (M : ℝ) * ∑ j ∈ range n, ((p : ℝ) / q) ^ (j + 1) / (j + 1) ≤ serHi p q M n := by
  have h := le_serHiAux p q M hq n 0 ((M * p + q - 1) / q) 0 (by
    have h1 := nat_ceil_div_ge (M * p) q hq
    push_cast at h1; rw [zero_add, pow_one, ← mul_div_assoc]; exact h1) (by simp)
  simpa [serHi] using h

/-- **Certified brackets for `−log(1 − p/q)`** with denominator `M`, given the tail condition
`M p^(n+1) q ≤ q^(n+1) (q − p)` (i.e. the series tail is at most `1/M`). -/
theorem neg_log_mem_fix (p q M n : ℕ) (hq : 0 < q) (hpq : p < q) (hM : 0 < M)
    (herr : M * p ^ (n + 1) * q ≤ q ^ (n + 1) * (q - p)) :
    ((serLo p q M n : ℝ) - 1) / M ≤ -Real.log (1 - (p : ℝ) / q) ∧
      -Real.log (1 - (p : ℝ) / q) ≤ ((serHi p q M n : ℝ) + 1) / M := by
  set x : ℝ := (p : ℝ) / q with hx
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one hq']; exact_mod_cast hpq
  have habs : |x| = x := abs_of_nonneg hx0
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [habs]; exact hx1) n
  rw [habs, abs_le] at h
  -- the tail is at most `1/M`
  have htail : x ^ (n + 1) / (1 - x) ≤ 1 / M := by
    have hqp : (0 : ℝ) < (q : ℝ) - p := by
      have : (p : ℝ) < q := by exact_mod_cast hpq
      linarith
    have hR : ((M * p ^ (n + 1) * q : ℕ) : ℝ) ≤ ((q ^ (n + 1) * (q - p) : ℕ) : ℝ) := by
      exact_mod_cast herr
    push_cast [Nat.cast_sub hpq.le] at hR
    have e2 : x ^ (n + 1) / (1 - x) = ((p : ℝ) ^ (n + 1) * q) / ((q : ℝ) ^ (n + 1) * (q - p)) := by
      rw [hx, div_pow]; field_simp
    rw [e2, div_le_div_iff₀ (by positivity) hM']
    linarith
  have hlo := serLo_le p q M n hq
  have hhi := le_serHi p q M n hq
  rw [← hx] at hlo hhi
  set Sx := ∑ j ∈ range n, x ^ (j + 1) / (j + 1) with hSx
  have hMM : (1 : ℝ) / M * M = 1 := by field_simp
  constructor
  · have k1 : Sx - 1 / M ≤ -Real.log (1 - x) := by linarith [h.2, htail]
    rw [div_le_iff₀ hM']
    have k2 := mul_le_mul_of_nonneg_right k1 hM'.le
    have k3 : (Sx - 1 / M) * M = M * Sx - 1 := by rw [sub_mul, hMM]; ring
    linarith
  · have k1 : -Real.log (1 - x) ≤ Sx + 1 / M := by linarith [h.1, htail]
    rw [le_div_iff₀ hM']
    have k2 := mul_le_mul_of_nonneg_right k1 hM'.le
    have k3 : (Sx + 1 / M) * M = M * Sx + 1 := by rw [add_mul, hMM]; ring
    linarith

/-! ### The reduction, as a total function -/

namespace LLL

def dot3 (u v : Array ℤ) : ℤ := u[0]! * v[0]! + u[1]! * v[1]! + u[2]! * v[2]!

def rowSub (u v : Array ℤ) (q : ℤ) : Array ℤ :=
  #[u[0]! - q * v[0]!, u[1]! - q * v[1]!, u[2]! - q * v[2]!]

def get2 (a : Array (Array ℤ)) (i j : ℕ) : ℤ := (a[i]!)[j]!

def set2 (a : Array (Array ℤ)) (i j : ℕ) (x : ℤ) : Array (Array ℤ) := a.set! i (a[i]!.set! j x)

/-- Integral LLL (Cohen, *A Course in Computational Algebraic Number Theory*, Alg. 2.6.7) for
three vectors, `δ = num/den`, at most `fuel` iterations; returns the transformation rows.  Its
output is untrusted: `LatG.check` verifies everything it uses. -/
def lll3 (B0 : Array (Array ℤ)) (num den : ℤ) (fuel : ℕ) : Array (Array ℤ) := Id.run do
  let n := 3
  let mut b : Array (Array ℤ) := #[#[0, 0, 0], B0[0]!, B0[1]!, B0[2]!]
  let mut H : Array (Array ℤ) := #[#[0, 0, 0], #[1, 0, 0], #[0, 1, 0], #[0, 0, 1]]
  let mut d : Array ℤ := #[1, dot3 B0[0]! B0[0]!, 0, 0]
  let mut lam : Array (Array ℤ) := Array.replicate 4 #[0, 0, 0, 0]
  let mut k := 2
  let mut kmax := 1
  for _ in [0:fuel] do
    if k > n then break
    if k > kmax then
      kmax := k
      for j in [1:k+1] do
        let mut u := dot3 b[k]! b[j]!
        for i in [1:j] do
          u := (d[i]! * u - (get2 lam (k) (i)) * (get2 lam (j) (i))) / d[i-1]!
        if j < k then lam := set2 lam k j u else d := d.set! k u
    let l := k - 1
    if 2 * ((get2 lam (k) (l))).natAbs > (d[l]!).natAbs then
      let q := (2 * (get2 lam (k) (l)) + d[l]!) / (2 * d[l]!)
      b := b.set! k (rowSub b[k]! b[l]! q)
      H := H.set! k (rowSub H[k]! H[l]! q)
      lam := set2 lam k l ((get2 lam (k) (l)) - q * d[l]!)
      for i in [1:l] do
        lam := set2 lam k i ((get2 lam (k) (i)) - q * (get2 lam (l) (i)))
    let lk := (get2 lam (k) (k-1))
    if den * d[k]! * d[k-2]! < num * d[k-1]! ^ 2 - den * lk ^ 2 then
      let bk := b[k]!
      b := (b.set! k b[k-1]!).set! (k-1) bk
      let hk := H[k]!
      H := (H.set! k H[k-1]!).set! (k-1) hk
      for j in [1:k-1] do
        let t := (get2 lam (k) (j))
        lam := set2 lam k j (get2 lam (k-1) (j))
        lam := set2 lam (k-1) j t
      let B := (d[k-2]! * d[k]! + lk ^ 2) / d[k-1]!
      for i in [k+1:kmax+1] do
        let t := (get2 lam (i) (k))
        let nik := (d[k]! * (get2 lam (i) (k-1)) - lk * t) / d[k-1]!
        lam := set2 lam i k nik
        lam := set2 lam i (k-1) ((B * t + lk * nik) / d[k]!)
      d := d.set! (k-1) B
      k := max 2 (k-1)
    else
      for i' in [0:k-2] do
        let l := k - 2 - i'
        if 2 * ((get2 lam (k) (l))).natAbs > (d[l]!).natAbs then
          let q := (2 * (get2 lam (k) (l)) + d[l]!) / (2 * d[l]!)
          b := b.set! k (rowSub b[k]! b[l]! q)
          H := H.set! k (rowSub H[k]! H[l]! q)
          lam := set2 lam k l ((get2 lam (k) (l)) - q * d[l]!)
          for i in [1:l] do
            lam := set2 lam k i ((get2 lam (k) (i)) - q * (get2 lam (l) (i)))
      k := k + 1
  return #[H[1]!, H[2]!, H[3]!]

/-- `(Uᵀ)⁻¹·det(Uᵀ)` (the inverse when `det = ±1`; `LatG.check` verifies `U·Vᵀ = I`). -/
def adjT (U : Fin 3 → Fin 3 → ℤ) : Fin 3 → Fin 3 → ℤ :=
  let a := U 0 0; let b := U 1 0; let c := U 2 0
  let d := U 0 1; let e := U 1 1; let f := U 2 1
  let g := U 0 2; let h := U 1 2; let i := U 2 2
  let det := a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
  ![![(e * i - f * h) * det, (c * h - b * i) * det, (b * f - c * e) * det],
    ![(f * g - d * i) * det, (a * i - c * g) * det, (c * d - a * f) * det],
    ![(d * h - e * g) * det, (b * g - a * h) * det, (a * e - b * d) * det]]

end LLL

/-- The certificate for one step, with the reduction computed: `C = 10^e`, `X = 10^Xe`,
claimed `λ = 10^(−f)`, rounded logs from the lower brackets. -/
def mkLat (e Xe f : ℕ) (lo2 lo3 : ℚ) : LatG :=
  let C : ℤ := 10 ^ e
  let c2 : ℤ := ⌊(C : ℚ) * lo2 + 1 / 2⌋
  let c3 : ℤ := ⌊(C : ℚ) * lo3 + 1 / 2⌋
  let A := LLL.lll3 #[#[1, 0, c2], #[0, 1, c3], #[0, 0, C]] 99 100 (10 ^ 8)
  let U : Fin 3 → Fin 3 → ℤ := fun i j => LLL.get2 A i.val j.val
  ⟨e, 10 ^ Xe, f, c2, c3, U, LLL.adjT U⟩

end CollatzMoonshot.FrontA.TwoLog
