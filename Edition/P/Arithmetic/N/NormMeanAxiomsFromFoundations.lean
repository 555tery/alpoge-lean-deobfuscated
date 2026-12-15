/- Reading edition
Assembles subspace extension, volume transformation, and common orthogonal basis results
from the adelic foundations to derive the norm and mean degree axioms.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

namespace ArithmeticCore.ValuedFunctionFields

theorem norm_mean_axioms_of_foundations (s : AdelicFoundations) (c : FunctionFieldInputs) : NormMeanDegreeAxioms := by
  have hSub10 : OrthogonalBasisExtension2 := s.sub
  have hInit6 : VolumeTransformByDet := s.init2
  have hCommon : CommonOrthogonalBasis := s.common hSub10 hInit6
  have hInter2 : SupNormOrthogonalizable := s.inter hCommon
  have hReduce7 : QuotientNormOrthogonalizable := s.reduceStep hSub10
  have hDescend4 : DropRestrictionBound := s.descend2 hSub10 hInit6 hCommon hReduce7
  have hLevelBound9 : DropLowerBoundByDet := s.levelBound3 hInit6 hCommon
  have hLevel11 : ExistsGaloisEnlargement := s.level
  have hMoveStep : GaloisActsOnPoints := s.move
  have hExtend4 : PlaceRealizedByValuation := s.extend c hLevel11
  have hRestr : ExistsPlaceProjection := s.restr c hExtend4
  have hMultiplier2 : ValueGroupDiscrete := s.exists_local_uniformizer_pow_factorization c hRestr
  have hResidue7 : ResidueFieldIsBase := s.residue c hRestr
  have hConj5 : ComparableImpliesConjugate := s.conj c hLevel11 hRestr
  have hBoth2 : CofiniteAnd := s.both c hLevel11 hRestr hMultiplier2
  have hMapTwo : LocallyConstantComp := s.map₂ hLevel11 hBoth2
  have hOff3 : CofiniteNotComparable := s.off c hRestr hMultiplier2
  have hFinite23 : CofiniteFiniteCover := s.finite c hLevel11 hRestr
  have hLinear8 : FirstMomentIsIntegral := s.linear2 c hLevel11 hRestr hMultiplier2 hFinite23 hOff3
  have hSum15 : IntegralOfPlaceFunction := s.sum c hRestr hMultiplier2 hOff3 hLinear8
  have hFrame18 : FrameCanonicalFormula := s.frame c hRestr hMultiplier2
  have hProduct12 : ProductFormula3 := s.product c hLevel11 hRestr hMultiplier2 hLinear8 hSum15
  have hInv11 : IntegralGaloisInvariant := s.inv c hLevel11 hRestr hMultiplier2 hMoveStep hConj5 hFinite23 hLinear8 hSum15
  have hPairModel : LocalRamificationStructure := s.components2 c hLevel11 hRestr hMultiplier2 hConj5
  have hSpaceStep : NormScalingInvarianceAll := by
    intro Ω V V' _ _ _ _ _ b
    exact ⟨hSub10 Ω V b, hInit6 Ω V b, hCommon Ω V b, hInter2 Ω V b, hReduce7 Ω V V' b, hDescend4 Ω V b,
      hLevelBound9 Ω V b⟩
  have hFieldStep3 : ScaledPointStructure := by
    intro L Ω _ _ _ t hb
    exact { linear2 := hLinear8 L Ω t hb, map₂ := hMapTwo L Ω t hb, both := hBoth2 L Ω t hb, off := hOff3 L Ω t hb
            finite := hFinite23 L Ω t hb, product := hProduct12 L Ω t hb, move := hMoveStep L Ω t hb
            conj := hConj5 L Ω t hb, inv := hInv11 L Ω t hb, residue := hResidue7 L Ω t hb
            exists_local_uniformizer_pow_factorization := hMultiplier2 L Ω t hb, level := hLevel11 L Ω t hb, components2 := hPairModel L Ω t hb
            slot_optional_label_card_le := fun N => by
              obtain ⟨hc, π, hπ⟩ := hRestr L Ω t hb N
              exact ⟨hc, π, hπ.1, hπ.2.1, hπ.2.2, hSum15 L Ω t hb N π hπ, hFrame18 L Ω t hb N π hπ⟩ }
  have hSetup7 : AdelicSubspaceRestricts := s.setup3 hSpaceStep hFieldStep3
  have hNormalize3 : AdelicDegreeOfBasis := s.normalize2 hSpaceStep hFieldStep3 hSetup7
  have hCompare8 : AdelicDegreeOfLine := s.compare2 hSpaceStep hFieldStep3 hSetup7 hNormalize3
  have hProdBound8 : AdelicDegreeDifference := s.prodBound hSpaceStep hFieldStep3 hNormalize3
  have hDProd : AdelicDegreeOfProduct := s.dProd hSpaceStep hFieldStep3 hNormalize3
  have hEstimate41 : AdelicDegreeOfImage := s.estimate hSpaceStep hFieldStep3 hSetup7 hNormalize3 hProdBound8
  have hRefine : AdelicImageDegreeBound := s.refineBound hSpaceStep hFieldStep3 hSetup7 hNormalize3 hEstimate41
  have hCombine5 : AdelicDegreeSubmodular := s.combine7 hSpaceStep hFieldStep3 hSetup7 hNormalize3 hDProd hEstimate41 hRefine
  have hLocalize : ExistsSlopeBound := s.localize2 hSpaceStep hFieldStep3 hSetup7 hNormalize3 hCompare8
  have hSelect3 : LocalBasisChangeInField := s.selectData hSpaceStep hFieldStep3
  have hTransfer24 : IndependentSmallSectionsBound := s.transfer9 hSpaceStep hFieldStep3 c hSetup7 hNormalize3 hSelect3
  have hExtendData : ExistsUniformlyAdaptedLevel := s.extend6 hSpaceStep hFieldStep3 hSetup7 hNormalize3 hSelect3
  have hGlue2 : SiegelLemmaUniform := s.glue3 hSpaceStep hFieldStep3 c hSetup7 hNormalize3 hCompare8
  have hAssemble3 : RankTwoVectorNearAverage := s.assemble8 hSpaceStep hFieldStep3 c hSetup7 hNormalize3 hCompare8 hExtendData hGlue2
  have hConclude : ExistsVectorNearAverage := s.conclude hSpaceStep hFieldStep3 hSetup7 hNormalize3 hCompare8 hEstimate41 hLocalize hCombine5 hAssemble3
  have hFinal17 : SlopeBoundOfBilinear := s.residueKernelDifferential hSpaceStep hFieldStep3 hSetup7 hNormalize3 hCompare8 hEstimate41 hRefine hLocalize hConclude
  refine ⟨hSpaceStep, hFieldStep3, ?_⟩
  intro L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _
  exact ⟨hSetup7 L Ω t hb V V' V'', hNormalize3 L Ω t hb V V' V'', hCompare8 L Ω t hb V V' V'',
    hProdBound8 L Ω t hb V V' V'', hEstimate41 L Ω t hb V V' V'', hRefine L Ω t hb V V' V'',
    hCombine5 L Ω t hb V V' V'', hDProd L Ω t hb V V' V'', hConclude L Ω t hb V V' V'',
    hLocalize L Ω t hb V V' V'', hFinal17 L Ω t hb V V' V'', hSelect3 L Ω t hb V V' V'',
    hTransfer24 L Ω t hb V V' V''⟩

end ArithmeticCore.ValuedFunctionFields
