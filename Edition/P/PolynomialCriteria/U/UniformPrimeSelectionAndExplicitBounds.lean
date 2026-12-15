/- Reading edition
Combines coordinate approximation and amplification estimates to establish uniform prime
selection, then assembles two explicit conclusions under radical cutoff and reduction
hypotheses.
-/

import P.PolynomialCriteria.A.AmplifiedCoordinateVanishingBound
import P.PolynomialCriteria.C.CoordinateVanishingToPrimeSelection
import P.PolynomialCriteria.W.WittConstraintComparisonAndRuleLength
import P.PolynomialCriteria.P.PrimeSelectionCutoffGrowthBounds
import P.Arithmetic.F.FrobeniusScaleParameterBounds
import P.Elimination.W.WittGridExtensionAndCertificateFamily
import P.AuxiliaryPolynomials.A.AuxiliaryPolynomialAssembly
import P.Arithmetic.C.ComponentAssemblyTransfer
import P.AdditionalResults.A.AbcTripleTowerAndLogGap

namespace ArithmeticCore.AbcCriteria

theorem uniform_prime_selection_bound : IsUniformBound PrimeSelectionBound enlargeGrowth :=
  prime_selection_of_coordinate_vanishing _ (lengthToSelectionReduction_holds PolynomialElimination.extend_from_bounded_grid _
      (scale_to_length_reduction (HasUniformCoordinateApproximation.depthIndex
      ExtendedVars.canTransfer.transfer_of_components)))

theorem explicit_bounds_of_radical_cutoffs (radius2 : ∀ j, 2 ≤ j → LogRadicalLowerBoundAboveCutoff j
    (cutoffAt enlargeGrowth j)) (size : SizeBound) (nat : NaturalInequalityReduction)
    (h : LogGapReduction) : StatementData.AbcTripleTowerThirtySix ∧ StatementData.AbcTripleLogGapThirtySix :=
  ⟨naturalInequality_tower2 radius2 (cutoff_reduction size) nat, fun a b c ha hb hab e hc hl => by
    simpa using log_gap_36_144 radius2 (cutoff_reduction size) h a b c ha hb hab e hc (by simpa using hl)⟩

end ArithmeticCore.AbcCriteria
