/- Reading edition
Records short implications yielding theta Jacobian nondegeneracy from alternate target or
gradient independence inputs, and the theta zero-locus statement from an auxiliary input.
-/

module
public import P.AbelianHeights.T.ThetaReductionImplications

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem theta_jacobian_of_alternate_target (h : ThetaFirstJetIndependence) (hO : alternateTargetImplication) :
    thetaRatioJacobianNonzero :=
  hO h

theorem theta_zero_locus_of_auxiliary (h : ThetaImageHomogeneousEquations) (hO : auxiliaryStatementImplication) :
    idealZerosAreThetaPoints :=
  hO h

theorem theta_jacobian_of_gradient_indep (h : EvenLevelThetaFirstJetIndependence) (hO : gradientIndependenceImplication) :
    thetaRatioJacobianNonzero :=
  hO h

end ArithmeticCore.AbelianHeights2
