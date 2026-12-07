/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogNineAnalytic
import CollatzMoonshot.FrontA.TwoLogNineLattice

/-!
# Exponent `9` for every height `H ≥ 2`, under Rosser–Schoenfeld

The seven-factor kernel under `RosserSchoenfeldPsi` covers `H ≥ 10^13110`
(`log23_large_nine`, `log23_large_rhin_nine`); seven lattice steps and a brute force cover
`2 ≤ H ≤ 10^13110` unconditionally (`log23_range_nine`, `log23_range_nine_rhin`).
-/

namespace CollatzMoonshot.FrontA.TwoLog

/-- **Exponent `9` for all heights in Rhin's convention, under Rosser–Schoenfeld.** -/
def RhinImprovementNineRS : Prop := RosserSchoenfeldPsi → RhinHeightLog23Measure 9

/-- **Exponent `9` for every height `H ≥ 2`** (full height), conditional only on
Rosser–Schoenfeld's `ψ(x) ≤ 1.03883x`. -/
theorem allHeight_measure_nine_RS (hRS : RosserSchoenfeldPsi) : AllHeightLog23Measure 9 :=
  allHeight_of_split (log23_large_nine hRS) log23_range_nine

/-- **Exponent `9` for every `H' = max(|b|,|d|) ≥ 2`** (Rhin's height), under Rosser–Schoenfeld. -/
theorem rhinHeight_measure_nine_RS : RhinImprovementNineRS := fun hRS =>
  rhinHeight_of_split (log23_large_rhin_nine hRS) log23_range_nine_rhin

end CollatzMoonshot.FrontA.TwoLog
