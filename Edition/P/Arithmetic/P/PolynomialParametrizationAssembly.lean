/- Reading edition
Combines polynomial degree bounds, denominator cancellation, stage evaluations and
coordinate quotient estimates to establish the parametrization principle.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2

theorem assemble_polynomial_parametrization (hcard : SectionInputCardBound) (hfb : ComplementaryPowerProductBound)
    (hUpperBound7 : StageFactorPolynomialBound) (hdb : ClearedNumeratorBound) (hln : ShapeMonomialBound)
    (hComparison5 : ShapeCoordinateNumeratorBound) (hgn : StageCoordinateProductBound) (hFinalBound11 : UnivariateRelationBound) (hEntryAux : ClearedStageNumeratorBounds)
    (hfe : ComplementaryPowerCancellation) (hfr : StageFactorEvaluation) (hJacobianSpec : DependentJacobianSpecialization) (hChartEval : DifferenceChartEquationEvaluation)
    (hul : StageRescalingIdentities) (huf : ShapeDenominatorClearing) (hDenomCancel : StageDenominatorCancellation)
    (hFactorTransfer : StageFactorBoundsTransfer) (hEntryBounds : StageEntryPolynomialRepresentation) (hReconstruct : StageInputReconstruction) (hfp : SectionInputsOfAllEntries)
    (hfd : StageDenominatorNonvanishing) (hfl : ClearedEvaluationBound) (hfc : CoordinateQuotientBound) : ParametrizationFromPolynomialBounds := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have hLevelSet : StageParameterHypotheses D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, hRatioBound⟩ := hdb hL hfb hUpperBound7 s r D W T θ e t g φ P 𝓛 hLevelSet
  obtain ⟨-, -, hu, hWitness, hTriangle, hMemRadical, hloc, hinv, productConfig⟩ := hln hL s r D W T θ e t g φ P 𝓛 hLevelSet
  obtain ⟨hEntryBound, hAux5⟩ := hEntryAux s r D W T θ e t g φ P 𝓛 hRatioBound hu hWitness hTriangle hMemRadical hloc hinv productConfig
    (hComparison5 hL s r D W T θ e t g φ P 𝓛 hLevelSet) (hgn hL s r D W T θ e t g φ P 𝓛 hLevelSet)
  refine ⟨SectionInputIndex s r φ, inferInstance, basis2 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => hEntryBound _ _ _, fun j f => hAux5 _ _, hFinalBound11 hL s r D W T θ e t g φ P 𝓛 hLevelSet⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 hLevelSet R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 hLevelSet R c x E hE
    have hGLeN := hDenomCancel hfe s r D W T θ e t g φ P 𝓛 hLevelSet R c x E hE
    have hu' := hFactorTransfer hfe hfr hJacobianSpec s r D W T θ e t g φ P 𝓛 hLevelSet hRatioBound R c x E hE
    refine ⟨clearedRepresentatives P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        hGLeN f j⟩⟩⟩, hu'.1, hu'.2,
      hEntryBounds hfe s r D W T θ e t g φ P 𝓛 hLevelSet hRatioBound hEntryBound R c x E hE,
      hReconstruct hfe s r D W T θ e t g φ P 𝓛 hLevelSet R c x E hE,
      hChartEval s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU hIndexJ hE
    have hδ := hfd hfr hJacobianSpec s r D W T θ e t g φ P 𝓛 hLevelSet F c z hU hIndexJ
    have hLocalMax := hfl hfe hfr hJacobianSpec hfd s r D W T θ e t g φ P 𝓛 hLevelSet F c z hF hU hIndexJ
    have hcol := hfc hfe hfr hJacobianSpec hfd s r D W T θ e t g φ P 𝓛 hLevelSet F c z hF hU hIndexJ
    refine ⟨tailCoords z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(hLocalMax (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (hChartEval s r φ F 𝓛 c (tailCoords z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (hLocalMax (j.getD 0) f).1 o
      · exact (hLocalMax (j.getD 0) f).2.1 l
      · exact (hLocalMax (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (hLocalMax (j.getD 0) f).2.2.2.1 o
    · simp [coord2, tailCoords, evaluationHom2]
    · simp [tangentVariable, tailCoords, evaluationHom2]

end ArithmeticCore.FixedDegree2
