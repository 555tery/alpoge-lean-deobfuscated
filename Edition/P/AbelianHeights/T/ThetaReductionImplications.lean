/- Reading edition
Records three conditional implications between intermediate statements, one deriving the
target from theta gradient linear independence, whose precise content depends on
predicates defined elsewhere.
-/

module
public import P.AbelianHeights.R.RegularFormChartExpansionAssembly
public import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

def alternateTargetImplication : Prop :=
  ThetaFirstJetIndependence → thetaRatioJacobianNonzero

def auxiliaryStatementImplication : Prop :=
  ThetaImageHomogeneousEquations → idealZerosAreThetaPoints

def gradientIndependenceImplication : Prop :=
  EvenLevelThetaFirstJetIndependence → thetaRatioJacobianNonzero

end ArithmeticCore.AbelianHeights2
