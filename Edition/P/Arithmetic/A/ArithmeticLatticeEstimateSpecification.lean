/- Reading edition
Defines the collection of arithmetic lattice estimates, specializes a filtration estimate
to reductions, and derives the collection from its component inequalities.
-/

import P.Arithmetic.A.AdmissibleRegionFromRecovery

section

noncomputable section

namespace ArithmeticCore.E.Preliminaries

def arithmeticLatticeEstimates : Prop :=
  WeightedShiftedRelationBounds ∧ WeightedShiftedRelationTriangle ∧ degreeAndJoinDefectBounds ∧
      GeneratedEvalDegreeBound ∧ extendLie ∧ PrimeSubsetSelection ∧ ExpressionDefectExceptionalPrimesBound ∧
      ReductionSupInfDistBound ∧ ReductionEvalDistBound ∧ admissibleRegion ∧ UnipotentCriterion ∧ totalVGram ∧
      HasBoundedEqualityExpansion ∧ reducedFiltrationStepEstimate

theorem reduced_filtration_step_estimate : reducedStepFromStepEstimate := fun h A P y w v e r b hWitness hr hl hd =>
    h _ (A.restrictValue P y) w v e r b hWitness hr hl hd

theorem assemble_arithmetic_lattice_estimates (e1 : WeightedShiftedRelationBounds) (e2 : WeightedShiftedRelationTriangle)
    (one_le_I_two : degreeAndJoinDefectBounds) (hWidthBound : evalDegreeFromPairBounds) (mk : extendLie)
    (exists_homogeneous_form2 : PrimeSubsetSelection) (rho_inv_mul_rho : conjugationReduction)
    (r1 : ReductionSupInfDistBound)
    (r2 : evalReductionFromSupInf) (map_uniformizer_lt_one_not_over : UnipotentCriterion) (binaryEncode :
        totalVGram) (exists_bezout_on_zero_locus : stepEstimateFromGaussianTailBounds) : arithmeticLatticeEstimates :=
  have w := hWidthBound one_le_I_two
  have n := exists_bezout_on_zero_locus map_uniformizer_lt_one_not_over binaryEncode
  have m := rho_inv_mul_rho mk one_le_I_two w
  have r := r2 r1
  ⟨e1, e2, one_le_I_two, w, mk, exists_homogeneous_form2, m, r1, r, reduction_estimate_of_defect_bound r m,
      map_uniformizer_lt_one_not_over, binaryEncode, n, reduced_filtration_step_estimate n⟩

end ArithmeticCore.E.Preliminaries
