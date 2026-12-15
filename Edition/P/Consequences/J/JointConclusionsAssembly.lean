/- Reading edition
Combines Kronecker congruences, Puiseux root bounds, Fricke function facts, j-function
properties, local-to-global height estimates and the subgroup trichotomy to obtain the
joint conclusions.
-/

module
public import P.Consequences.E.ExceptionalJExclusionAndTorsionReduction
public import P.Consequences.A.AuxiliaryElementsForPairedTorsionHeights

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem auxiliary_data_implies_joint_conclusions (hKr : kroneckerCongruence) (hRG : puiseuxRootBound)
    (hIndepAux2 : intertwinerCompatibleMultiples) (hRpowLe : twistedCommutatorCompatibleMultiples)
    (hCoeffVanish2 : PrimeDiagonalModularPolynomial) (hTranslate2 : orbitPolynomialIntegral) (hTwoBound :
        TwoVariableQExpansionPolynomialInJ)
    (hKFInput : SymmetricFunctionsPolynomialInJ) (hPairs : wpDifferenceUnits) (hHoms : matrixAgreementRigidity)
    (hFiniteFibre : jSurjectiveOrbits) (hOrderBound3 : jRamificationOrder) (hJRel : latticeJEqJ) (hW8 :
        frickeInvariance) (hWBound : frickeIntegralExpansion)
    (hGAuxiliary2 : frickeGaloisAction) (hWAux4 : frickeRelations) (hPAux : PairedTorsionEvaluationData) (hPAux2 :
        LocalToGlobalHeightEstimate)
    (hG3 : SmallSplitPrimeOutsideSet) (hD : MatrixSubgroupTrichotomy) (hTB : GeometricTorsionProductIdentity) :
        AuxiliaryDataImpliesJointConclusions := by
  intro hL
  have hT : KroneckerFrickeInputs := ⟨hKr, hRG, hIndepAux2, hRpowLe, hCoeffVanish2, hTranslate2, hTwoBound,
      hKFInput, hPairs, hHoms, hFiniteFibre, hOrderBound3,
    hJRel, hW8, hWBound, hGAuxiliary2, hWAux4⟩
  exact ⟨torsion_reduction_of_subgroup_trichotomy hT hPAux hPAux2 hG3 hD hTB hL,
    paired_torsion_height_reduction hT hPAux hPAux2 hG3 hL⟩

end ArithmeticResults
