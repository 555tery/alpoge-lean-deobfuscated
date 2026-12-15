/- Reading edition
Assembles arithmetic lattice estimates including uniform reduction outside exceptional
primes and separately combines shifted relation, centered filtration and interval
decomposition bounds.
-/

module

public import P.Arithmetic.L.LatticeEvaluationOutsideExceptionalPrimes

@[expose] public section

noncomputable section

namespace ArithmeticCore.E.Preliminaries

def arithmeticLatticeEstimates : Prop :=
  hKPow ∧ WeightedShiftedRelationTriangle ∧ degreeAndJoinDefectBounds ∧ hWLe3 ∧ extendLie ∧ PrimeSubsetSelection ∧ ExistsLocalChart ∧ ReductionSupInfDistBound ∧ hVolumeBound ∧ admissibleRegion ∧ UnipotentCriterion ∧ totalVGram ∧ HasBoundedEqualityExpansion ∧ reducedFiltrationStepEstimate

def shiftedRelationAndFiltrationEstimates : Prop := GeometricPointStabilizers ∧ weightedShiftedRelationDeficitBound ∧ hEAux7 ∧ hCLeMul ∧ centeredStepLocalDistanceBound ∧ centeredStepQuadraticDistanceBound ∧ WellFormed ∧ hKDLeW ∧ GrowthHypothesis

theorem reduced_filtration_step_estimate : reducedStepFromStepEstimate := fun h A P y w v e r b hBound hr hl hd => h _ (A.restrictValue P y) w v e r b hBound hr hl hd

theorem assemble_arithmetic_lattice_estimates (e1 : hKPow) (e2 : WeightedShiftedRelationTriangle) (one_le_I_two : degreeAndJoinDefectBounds) (hWLowerBound : evalDegreeFromPairBounds) (mk : extendLie) (exists_homogeneous_form2 : PrimeSubsetSelection) (hMeasureEq2 : conjugationReduction) (r1 : ReductionSupInfDistBound)
    (r2 : evalReductionFromSupInf) (unipotentCriterion_holds : UnipotentCriterion) (binaryEncode : totalVGram) (exists_bezout_on_zero_locus : stepEstimateFromGaussianTailBounds) : arithmeticLatticeEstimates :=
  have w := hWLowerBound one_le_I_two
  have n := exists_bezout_on_zero_locus unipotentCriterion_holds binaryEncode
  have m := hMeasureEq2 mk one_le_I_two w
  have r := r2 r1
  ⟨e1, e2, one_le_I_two, w, mk, exists_homogeneous_form2, m, r1, r, reduction_estimate_of_defect_bound r m, unipotentCriterion_holds, binaryEncode, n, reduced_filtration_step_estimate n⟩

theorem assemble_shifted_filtration_estimates (hExpEqPow2 : GeometricPointStabilizers) (hArithmeticEq : weightedShiftedRelationDeficitBound) (hPenaltyBound : hEAux7) (cs : hCLeMul) (cg : centeredStepLocalDistanceBound) (cc : quadraticBoundFromLocalDistance) (wf : WellFormed) (wd : hKDLeW) (hFinal32 : GrowthHypothesis) : shiftedRelationAndFiltrationEstimates :=
  ⟨hExpEqPow2, hArithmeticEq, hPenaltyBound, cs, cg, cc cs cg, wf, wd, hFinal32⟩

end ArithmeticCore.E.Preliminaries
