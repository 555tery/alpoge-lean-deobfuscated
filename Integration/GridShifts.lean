import RationalAbc.LocalEstimate.GridShifts
import P.M57609

/-!
# Shifts and units in the original grid

Forget the commutation law of the original grid. The shift equations
and the finite support of its orthogonal idempotents suffice for both
parts of the input to the local estimate.
-/

noncomputable section

namespace RationalAbcReading.Original

open w439130.w873140
open LocalEstimate

-- Project 11 · P.M31216 · lines 67–78
-- Project 11 · P.M57609 · lines 27–30
-- Project 11 · P.M76083 · lines 213–218
theorem monomialShiftAndUnits : w556306 := by
  intro p _ ι _ _ dep Z
  let D : GridAction p dep Z.N.tov747052.w775052 :=
    { grid := Z.G.π
      action := Z.ϱ
      idem := Z.G.idem
      orthogonal := Z.G.w775305
      total := Z.G.total
      step := Z.ν
      rest := Z.r
      generator := Z.generator
      shift := Z.w727026
      remainder_shift := Z.w410106
      higher_level := Z.w734052 }
  exact monomial_shift_and_units D

end RationalAbcReading.Original
