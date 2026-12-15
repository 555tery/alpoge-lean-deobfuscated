/- Reading edition
Defines the implication from signed polynomial correctness and six additional hypotheses
to an effective discriminant bound for heights on differences of cones.
-/

import P.Arithmetic.A.ArithmeticSearchStatementInterfaces
import P.Arithmetic.E.EffectiveHeightBoundsForConeDifferences

namespace ArithmeticCore.SearchHeights2

open V.SchemeSetting2

def ChartHeightReduction2 : Prop := SignedPolynomialCorrectness → REPredClosure → DiophantineRelationClosure → DefinableFunctionClosure → EffectiveHeightSearch → GeneralCaseTransfer →
  HyperbolicGeneralCase → PartialHeightSearchUnderHyperbolicity

end ArithmeticCore.SearchHeights2
