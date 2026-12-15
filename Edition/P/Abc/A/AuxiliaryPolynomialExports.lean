/- Reading edition
Reexports the auxiliary polynomial method definitions and reduction steps, including
certificates, stage factors, membership specifications and contradiction reduction, into
the abc namespace.
-/

import P.PolynomialCriteria.P.PrimeSelectionRelationsAndCriteria

namespace ArithBounds.Abc.TwoStageMethod
export ArithmeticCore.AbcCriteria (
  PointIndex StageFactorIndex tripleForm relationPoly stageFactor stageExponent stageWeight minimumSize certificateSpace embedTwoVariables
  evaluatedWittTriple stageSpace HasCertificate CertificateFromBalance WeightTransferSpec CoordinateSubstitutionSpec
      SubstitutionWeightBounds
  FactorMembership FirstStageMembership SecondStageMembership CoprimePowerDecomposition RelationAndFactorBounds
      DegreeBalance PointAndWeights LogRadicalLowerBoundAboveCutoff LogRadicalBoundOfCertificateAndPrimeSelection
  CertificateOfAuxiliaryAndElimination FactorMembershipStep FirstStageImplication SecondStageReduction
      PointAndWeightsOfCoprimePowers ContradictionReduction)
end ArithBounds.Abc.TwoStageMethod
