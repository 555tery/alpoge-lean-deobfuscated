/- Reading edition
Combines coordinate swaps, support bounds, orbit estimates and filtration renaming laws to
establish compatibility of orbit lines with finite renamings.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2
import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

private theorem smul_apply_zero_of_apply_zero {p : ℕ} [Fact p.Prime] {v : WittCoordinates3 p} {l : ℕ} (c :
    ResidueClosureWittVectors p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem apply_ne_zero_of_smul_apply_ne_zero {p : ℕ} [Fact p.Prime] {v : WittCoordinates3 p} {l : ℕ} {c :
    ResidueClosureWittVectors p} (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (smul_apply_zero_of_apply_zero c e)

theorem orbitLineRenaming_of_inputs (eventually_low_gap_top : SwappedLineLaw) (hSwapGen : SwapGeneratorExists)
    (hLiftedAction : LiftedActionBasicProperties) (fname : FreshCoordinateFixedByRenaming)
    (hBasisLines : BasisLinesSupported) (hLineCompat : RenamingLineCompatibility) (cmFieldPropertiesProof :
        SupportedTeichmullerWords) (hSwapWordCompat : SwapRenamingWordCompatibility) (hOrbitPointCompat :
        RenamingOrbitPointCompatibility)
    (hz : CoordinateFiltrationRenaming) (hStepCancel : SupportedStepCancellation) (hPreservesSteps :
        RenamingPreservesSteps) (hShiftedLine : ShiftedLineCancellation) : OrbitLineRenamingCompatibility := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh hFinalCondition
  obtain ⟨i, hiNotMem, hiSpec, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (basisVector l)).support))
  have hiNeZero : i ≠ 0 := fun e => hiNotMem (e ▸ Finset.mem_insert_self _ _)
  have hviZero : v i = 0 := by
    by_contra hNonzero
    exact hiNotMem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hNonzero)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (basisVector l) i = 0 := fun l hl => by
    by_contra hNonzero
    exact hiNotMem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 hNonzero⟩)))
  obtain ⟨s, hs⟩ := hSwapGen p m i
  obtain ⟨hAtZero, hu', hi', hTransformedSpec⟩ := hLiftedAction p m g v i h0 hg0 hgh hu
  obtain ⟨gapThreshold, e1⟩ := eventually_low_gap_top p m Ω κ X Λ s i v j hs h0 hviZero hu hj
  obtain ⟨transformedGapThreshold, e2⟩ := eventually_low_gap_top p m Ω κ X Λ s i (liftedGeneratorAction g v) j hs hAtZero (hi' hgi) hu' hj
  have hLimitAux := hOrbitPointCompat lim cmFieldPropertiesProof hSwapWordCompat hz hLineCompat p W D S U lam
      m hU hI ok ι Ω κ X φ hφ link Λ.toWittOrbitPoints h g s i
    ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) hs hiNeZero (smul_apply_zero_of_apply_zero _ h0)
        (smul_apply_zero_of_apply_zero _ hviZero) hg0 hgh
    (fun l hl => ⟨hgi l (apply_ne_zero_of_smul_apply_ne_zero hl), hFinalCondition l (apply_ne_zero_of_smul_apply_ne_zero hl)⟩) hiSpec hfix
  rw [hTransformedSpec] at hLimitAux
  have hLevelTame : isTame (linearCombo (basisVector i : LevelVector p m) (m + 1 - j)) := .inl (linePoint_fg _ _)
  have hBasisSpanTame : isTame (toFamily2 (basisVector i : LevelVector p m)) := .inl (Submodule.fg_span_singleton _)
  have on := hBasisLines p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (mapFilt hφ) e1
  replace e2 := congrArg (mapFilt hφ) e2
  simp only [mapFilt, FiniteRankModel.isoTransfer_add] at e1 e2
  rw [← mapFilt, ← mapFilt, ← mapFilt, ← mapFilt, link _ hLevelTame, link _ hBasisSpanTame] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(hPreservesSteps p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [hLimitAux] at e1
  refine hShiftedLine p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _) (fun n hnBound hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (hPreservesSteps p W h).2 n _ (hfix _ hnBound) (hfix _ hdn)
      (hStepCancel p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n gapThreshold hnBound hdn)
  · exact hStepCancel p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n transformedGapThreshold hnBound hdn

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
