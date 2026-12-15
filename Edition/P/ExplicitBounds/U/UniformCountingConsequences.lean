/- Reading edition
Derives four field counts and a class-group torsion bound from a discriminant-support
count, using a cubic change of the precision parameter and an additional rescaling for
torsion.
-/

import P.ExplicitBounds.U.UniformFieldCountReductions
import P.ExplicitBounds.T.TorsionFromLocalPowerCounts
import P.ExplicitBounds.I.InertiaIndexAssembly
import P.ExplicitBounds.I.InertiaIndexDividesDiscriminant
import P.ExplicitBounds.R.RamifiedPrimeInertiaWitness

section

namespace ArithBounds.CountingFieldsBounds2.UniformCountConsequences
open CountingFields2

theorem counting_bounds_of_core {C : ℕ → ℕ} (core : DiscriminantSupportCountBound C) :
    UnramifiedOutsideWith2 (shiftedCubicConstant C) ∧ DiscriminantMultiplicityWith2 (shiftedCubicConstant C) ∧
      NearlyLinearWith2 (shiftedCubicConstant C) ∧ MalleUpperWith2 (shiftedCubicConstant C) ∧
      ClassGroupTorsionWith2 (scaledQuadraticConstant (shiftedCubicConstant C)) :=
  have h := unramified_outside_of_core core
  ⟨h, multiplicity_of_unramified_outside2 h, nearly_linear_of_unramified_outside h, malle_upper_of_unramified_outside2
      (FieldCounting.DiscriminantTools.index_power_divisibility_of_inertia FieldCounting.DiscriminantTools.ramified_has_inertia_holds
          FieldCounting.DiscriminantTools.inertia_index_power_dvd_discriminant) h,
    torsion_bound_of_local_power_count (local_power_count_of_unramified h)⟩

end ArithBounds.CountingFieldsBounds2.UniformCountConsequences
