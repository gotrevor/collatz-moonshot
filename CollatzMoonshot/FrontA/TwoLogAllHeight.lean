/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogHeadline

/-!
# An explicit measure for every height `H ≥ 2`

Rhin 1987 (Progress in Math. 71, p. 160, Proposition (7)) gives
`|a + b·log 2 + d·log 3| ≥ H'^(−13.3)` for **every** `(a, b, d)` with `H' = max(|b|,|d|) ≥ 2`
(constant `1`; Rhin's height omits `a`, see `RhinProp7`).  This module states the full-height
analogue, `H = max(|a|,|b|,|d|)`.
This is the classical effective form; unlike the `∃ c` statements it is not implied by an
ineffective theorem.  The explicit-constant measures (`log23_explicit_*`) give it above an
explicit threshold; the finite range below the threshold is a lattice-reduction computation.
-/

namespace CollatzMoonshot.FrontA.TwoLog

/-- **An explicit measure for all heights `H ≥ 2`, constant `1`:**
`H^(−μ) ≤ |a + b·log 2 + d·log 3|` for every nonzero integer `(a, b, d)` with
`H = max(|a|,|b|,|d|) ≥ 2`. -/
def AllHeightLog23Measure (μ : ℝ) : Prop :=
  ∀ a b d : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) → 2 ≤ max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|) →
    (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) ^ (-μ) ≤ |(a : ℝ) + b * Real.log 2 + d * Real.log 3|

/-- **Full-height transcription of Rhin 1987 (7), exponent `13.3`; not Rhin's convention.**
This uses the full height `H = max(|a|,|b|,|d|)`.  Rhin's Proposition (7) (Progress in Math. 71,
p. 160) uses the logarithms-only height `H' = max(|u₁|,|u₂|) ≥ 2`; the faithful statement is
`RhinProp7` (`TwoLogTwentyMeasure`), which supersedes this one. -/
def RhinExplicit133 : Prop := AllHeightLog23Measure 13.3

/-- Larger exponents are weaker (`H ≥ 2 > 1`). -/
theorem AllHeightLog23Measure.mono {μ μ' : ℝ} (h : AllHeightLog23Measure μ) (hμ : μ ≤ μ') :
    AllHeightLog23Measure μ' := by
  intro a b d hne hH
  refine le_trans ?_ (h a b d hne hH)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- Exponent `10` for all `H ≥ 2` under Rosser–Schoenfeld (proved in `TwoLogTwentyMeasure`). -/
def RhinImprovementRS : Prop := RosserSchoenfeldPsi → AllHeightLog23Measure 10

end CollatzMoonshot.FrontA.TwoLog
