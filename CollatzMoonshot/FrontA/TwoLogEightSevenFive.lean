/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import CollatzMoonshot.FrontA.TwoLogKernelEightThreshold
import CollatzMoonshot.FrontA.TwoLogEightLattice

/-!
# Exponent 7.50 at every height from Büthe and BKLNW

The every-index eighth-factor family supplies the large-height bound under
the rate `PsiRateE14`. The exact exponent-15/2 lattice chain covers
the complementary finite range. Both height conventions use constant one.
The literature-facing corollaries use the Büthe/BKLNW bridge;
the flagged Dusart hypothesis is not an input.
-/

namespace CollatzMoonshot.FrontA.TwoLog

/-- The exact lattice chain discharges the finite-height obligation. -/
theorem eightFiniteRange : EightFiniteRange := log23_range_eight_rhin

/-- Exponent 7.50 at every Rhin height, from the every-index eighth-factor family. -/
theorem everyIndexEightTarget : EveryIndexEightTarget :=
  everyIndexEightTarget_of_finite_range eightFiniteRange

/-- Exponent 7.50 with constant one at every full height at least two. -/
theorem eightAllHeight_seven_five (hP : PsiRateE14) : AllHeightLog23Measure 7.5 := by
  intro a b d hne h2
  rcases le_total ((10 : ℝ) ^ 188000)
      (max |(a : ℝ)| (max |(b : ℝ)| |(d : ℝ)|)) with h | h
  · exact log23_large_eight hP a b d hne h
  · exact log23_range_eight a b d hne h2 h

/-- Exponent 7.50 with constant one at every Rhin height at least two. -/
theorem eightRhinHeight_seven_five (hP : PsiRateE14) : RhinHeightLog23Measure 7.5 :=
  everyIndexEightTarget hP

/-- Every-height exponent 7.50 in the full height, from the two named literature inputs. -/
theorem allHeight_measure_seven_five_of_buthe_bklnw
    (hB : ButhePsi19) (hK : BKLNWPsiTable8Tail) : AllHeightLog23Measure 7.5 :=
  eightAllHeight_seven_five (psiRateE14_of_buthe_bklnw hB hK)

/-- Every-height exponent 7.50 in Rhin's height, from the two named literature inputs. -/
theorem rhinHeight_measure_seven_five_of_buthe_bklnw
    (hB : ButhePsi19) (hK : BKLNWPsiTable8Tail) : RhinHeightLog23Measure 7.5 :=
  eightRhinHeight_seven_five (psiRateE14_of_buthe_bklnw hB hK)

end CollatzMoonshot.FrontA.TwoLog
