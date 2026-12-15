/- Reading edition
Combines the paired scalar restriction construction with its degree bound to obtain a
degree theory from a house-bounded integral plane basis.
-/

import P.NumberFields.P.PairExpansionHeightAndDegreeBoundsPart2

noncomputable section
namespace ArithmeticCore.NumberFields

theorem degree_theory_of_basis_change : DegreeTheoryFromBasisChange := fun _A d _F _ _ _ω e _B he hInputCond =>
  ⟨TensorPowerLemmas.pairRestrictionDegreeTheory hInputCond.toArithmeticRestrictionOfScalars e d he, TensorPowerLemmas.scalar_restriction_degree_bound d hInputCond he⟩

end ArithmeticCore.NumberFields
