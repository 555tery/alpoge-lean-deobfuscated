/- Reading edition
Combines torsion coordinate heights, chart vanishing, finite-place bounds and logarithmic
lower bounds with tangent estimates to establish stage construction from scaling.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (LeadingMinorPivotBounds)

theorem assemble_torsion_evaluation (hz : SmallTangentOfZeroCodimension) (hh : LargeCoordinateOfNoSmallTangent)
    (hb : ParameterBoundStatement) (hfc : NonsingularColumnChoicesExist) (hn : TorsionCutParameterBound) (hfi : TorsionScaleAdmissibility)
    (hu : TorsionNonvanishingCondition) (he : TorsionCoordinateHeightBound) (hrel : TorsionChartEquationsVanish) (hinf : InfinitePlaceChartBound)
    (hfin : FinitePlaceChartBound) (hBetaLogSum : IndexedBetaLogSumLowerBound) (hg : DiagonalLogSumLowerBound) (hm : SectionMassInequality)
    (hx : FiniteScaleLogSumBound) (productConfig : UnindexedBetaLogSumLowerBound) (hLocalLowerBound : CoordinatePowerLocalLogLowerBound) : StageConstructionFromScaling := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u hUAux κ₁ S ν L hk hs hK hLast
    hKBound22 hKW hθ hT hDegLe21 hL hNondeg40 hIndexJ hxJ hSqrtPos hxSpec12 hCardLeTwo2 hBelowFind hLProdLower
  obtain ⟨hSGood, hsg, hSBound⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK hKBound22 hKW hT hDegLe21 hIndexJ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg hSBound (Nat.cast_nonneg _)) hNondeg40.ne_zero hNondeg40.dual)
      hSqrtPos
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs hSGood hsg hNondeg40 hxSpec12 hIndexJ hSqrtPos
  let d : HeightSetup F s r := ⟨K, D, W, T, y, importedProjectiveLevelBound 0 2 g, J, x, ν, L, u, hUAux, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V hNondeg40.ne_zero hNondeg40.dual hBelowFind.1
  obtain ⟨φ, hφ, κ, τ, hcard, hClsSpec, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have hZeroMem : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : RectangleRepresentation (Fin s ⊕ Fin r)).IsAdmissible12 W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have hPhiNonempty : Nonempty φ := ⟨(hsurj _ hZeroMem fun _ => finSumFinEquiv.symm).choose⟩
  let cls : RectangleRepresentation (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.IsAdmissible12 W then (hsurj κ' h τ').choose else Classical.choice hPhiNonempty
  let ch : StageChoices s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : PairedTorsionHypotheses d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, hLast, hKBound22, hKW, hθ, hT, hDegLe21, hL, hNondeg40, hIndexJ, hxJ, hSqrtPos, hxSpec12, hCardLeTwo2, hBelowFind, hLProdLower,
      rfl⟩
  have hc : AdmissibleChartChoices d g ch := by
    refine ⟨hClsSpec, fun κ' h τ' => ?_, hπ, hl₁⟩
    have hClsEq : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.IsAdmissible12 W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [hClsEq]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.exists_routing ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.stageRepresentatives ch e, d.infinitePlaceClass ch, d.finitePlaceClass ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact productConfig hLocalLowerBound F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact hBetaLogSum hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end ArithmeticCore.FixedDegree2
