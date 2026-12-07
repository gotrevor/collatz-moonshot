/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogEightHalfAnalytic
import CollatzMoonshot.FrontA.TwoLogEightHalfLattice
import CollatzMoonshot.FrontA.ChebyshevStair2310b

/-!
# Exponent `17/2` for every height `H ≥ 2`, with no hypothesis

The period-2310 staircase certificate with 120 steps (`ChebyshevStair2310b`) proves
`lcm(1..N) ≤ e^(1.043N)` for every `N` (`lcmRate_1043`).  At that rate the seven-factor kernel has
exponent `8.27` and `H^(−17/2)` holds for `H ≥ 10^45200` (`TwoLogEightHalfAnalytic`); a chain of
lattice steps at exponent `17/2` and a brute force cover `2 ≤ H ≤ 10^45200`
(`TwoLogEightHalfLattice`).

Headlines: `allHeight_measure_eightHalf`, `rhinHeight_measure_eightHalf :
UnconditionalRhinEightHalf`.
-/

namespace CollatzMoonshot.FrontA.TwoLog

/-- **`lcm(1..N) ≤ e^(1.043 N)` for every `N`**, unconditionally (staircase certificate). -/
theorem lcmRate_1043 : LcmRate 1.043 := fun N => ChebyshevCert.lcmUpto_le_S2310b N

/-- **Open question: an elementary certificate for `lcm(1..N) ≤ e^(1.02N)`** (true by
Rosser–Schoenfeld; the question is a finite, kernel-checkable certificate).  It would bring the
seven-kernel exponent to `μ(1.02) = 7.85` and an unconditional all-height exponent `8` within
reach.  Linear-programming numerics suggest that staircase certificates over a single period
saturate: joint fixed points `1.07658` (period 30), `1.05392` (period 210), `1.04254`
(period 2310), with the gain roughly halving per period, which extrapolates to a limit near
`1.03`.  A different certificate class (e.g. Diamond–Erdős-type constructions using several
periods) seems to be needed. -/
def LcmRateTwoPercent : Prop := LcmRate 1.02

/-- **Rhin's Proposition (7) with exponent `17/2`, unconditionally** (Rhin's height). -/
def UnconditionalRhinEightHalf : Prop := RhinHeightLog23Measure 8.5

/-- **Exponent `17/2` for every height `H ≥ 2`, unconditionally** (full height
`H = max(|a|,|b|,|d|)`). -/
theorem allHeight_measure_eightHalf : AllHeightLog23Measure 8.5 :=
  allHeight_of_split (log23_large_eightHalf lcmRate_1043) log23_range_eightHalf

/-- **Exponent `17/2` for every `H' = max(|b|,|d|) ≥ 2`, unconditionally** (Rhin's height;
Rhin 1987, Proposition (7), has `13.3`). -/
theorem rhinHeight_measure_eightHalf : UnconditionalRhinEightHalf :=
  rhinHeight_of_split (log23_large_rhin_eightHalf lcmRate_1043) log23_range_eightHalf_rhin

end CollatzMoonshot.FrontA.TwoLog
