/- Reading edition
Combines the full list of analytic, interpolation, factorization and parameter lemmas to
establish the transcendence parameter choice statement for the auxiliary Weierstrass
construction.
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

theorem transcendence_parameter_choice_holds (formHeight2 : PolarizationDirectionalVanish) (hHeightAux23 : AuxFunctionAnalyticAt)
    (hSum2 : ShiftedHalfPeriodNotInLattice) (hSumAux20 : CauchyDerivativeEstimate) (hFinalEstimate6 : StripInterpolationAssembly)
    (hAddStep : TranslateShiftsTorsionIndex) (hMinimalInput : BilinearBoundsFromShift) (hApprox4 : FactorizationFromLatticeAvoidance)
    (hGroupEstimate2 : TaylorCoefficientBoundAssembly) (hReduction34 : PigeonholeParameterInequality) (hConclusion9 :
        ParameterChoiceInequalities)
    (hInvariant : TaylorSmallnessAssembly) (hCriterion2 : VanishingCombinationAssembly) : TranscendenceParameterChoice :=
  fun hRelation24 hDiscr3 hConstruct2 hInput24 =>
    hCriterion2 formHeight2 hHeightAux23 hSum2 hInput24 (hMinimalInput hAddStep) hReduction34
      (hInvariant (hFinalEstimate6 hRelation24 hDiscr3) (hMinimalInput hAddStep) (hApprox4 hSum2)
          (hGroupEstimate2 hHeightAux23 hSum2 hSumAux20)
        hConclusion9) hConstruct2

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality
