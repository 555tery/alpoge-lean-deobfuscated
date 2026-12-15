/- Reading edition
Combines model estimates, height transfer, exchange, and equivariant renaming to derive a
lifting step involving two nested finite index sets.
-/

import P.NumberFields.R.RenamingAndSingleLevelLiftingPart2
import P.NumberFields.R.RelabelingAndModularDistance

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone MainTheorem2
open AuxiliaryTheory.PrimeCoordinates (pair2 restrictTo)

theorem level_step_lifting_of_subset : invarianceImprovementStep := by
  classical
  intro hM hT hX hSumHeight A n S I₀ I y δ e m hI hSetAux hTranslate2
  have sub : PrimeCoordinates.determinedBy (restrictTo I₀) (restrictTo I) :=
    pair_index_mutual_dependence ((PrimeCoordinates.Locality.restrict_dependsOn I₀).mono (Finset.coe_subset.2 hI))
  have hK := hM S
  have hReduceSmul : ∀ (P : A.pairConsistencyIndicator) (k : finiteRenamingGroup), A.restrictValue P (k • y) = k • A.restrictValue P y := fun P k => A.reduce_action P k y
  refine ⟨?_, fun hApply h hWeightCondition2 => ?_⟩
  · obtain ⟨exceptionalSet, hB1, h1⟩ := hTranslate2
    obtain ⟨N₀, hN₀⟩ := ArithmeticCore.E.HasBoundedFibers.isWindowWeight.LevelStepLifting.embedInterval S.W (fun P J => P ∉ exceptionalSet →
        ∃ (Γ : Type) (V : SampleDomain → Γ) (w : (A.upper_companion P).M.F), DependsOn V (J : Set CoordSlot) ∧
        Indep V (PrimeCoordinates.restrictTo I) ∧
        (∀ h : finiteRenamingGroup, CancelsOnSteps I₀ h → rename2 h V = V → h • w = w) ∧
        (∀ g : finiteRenamingGroup, CancelsOnSteps I₀ g → Indep (rename2 g V) (pair2 V (restrictTo I₀)) → dist w (g • w) ≤ δ) ∧
        dist (A.restrictValue P y) w ≤ e)
      (fun P J J' hIndexJ hq hP => by
        obtain ⟨Γ, V, w, hE, hCommute13⟩ := hq hP
        exact ⟨Γ, V, w, ArithmeticCore.E.HasBoundedFibers.isWindowWeight.LevelStepLifting.dependsOn_finset_mono hE hIndexJ, hCommute13⟩)
      (fun P hP => by
        by_cases hNotMem31 : P ∈ exceptionalSet
        · exact ⟨∅, fun h => absurd hNotMem31 h⟩
        · obtain ⟨Γ, V, w, hRecurrence5, hCommute13⟩ := h1 P hP hNotMem31
          obtain ⟨J, hIndexJ⟩ := hRecurrence5.1
          exact ⟨J, fun _ => ⟨Γ, V, w, hIndexJ, hRecurrence5, hCommute13⟩⟩)
    obtain ⟨g, K', hK', hRenaming⟩ := PrimeCoordinates.exists_involutive_swap_disjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have hIDisjointUnion : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have hKDisjointDiff : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have hFixesI : ArithmeticCore.E.HasBoundedFibers.IsRenamingAwayFrom I g := ⟨(I ∪ N₀) \ I ∪ K', hIDisjointUnion, (PrimeCoordinates.isInvolutiveSwap.renaming hRenaming).1⟩
    refine ⟨g, hFixesI, ?_⟩
    obtain ⟨-, -, hFixed54⟩ := hT S y (g • y) hSetAux (activeKeysBounded_smul S hSetAux g)
    have hLocalWitnesses : S.ForMostGoodPrimes m fun P => ∃ (Γ : Type) (V : SampleDomain → Γ) (w : (A.upper_companion P).M.F),
        DependsOn V (N₀ : Set CoordSlot) ∧ Indep V (PrimeCoordinates.restrictTo I) ∧
        (∀ h : finiteRenamingGroup, CancelsOnSteps I₀ h → rename2 h V = V → h • w = w) ∧
        (∀ g : finiteRenamingGroup, CancelsOnSteps I₀ g → Indep (rename2 g V) (pair2 V (restrictTo I₀)) → dist w (g • w) ≤ δ) ∧ dist (A.restrictValue P y) w ≤ e :=
      ⟨exceptionalSet, hB1, fun P hP hNotMem31 => hN₀ P hP hNotMem31⟩
    refine hK.mono (hK.and hLocalWitnesses hFixed54) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, hVCondition, hRecurrence5, hfix, hDistinct8, hdist⟩, -, h2b, -⟩ := hQ
    rw [hReduceSmul Q g] at h2b
    have hVDependsOnUnion : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset CoordSlot) : Set CoordSlot) :=
      ArithmeticCore.E.HasBoundedFibers.isWindowWeight.LevelStepLifting.dependsOn_finset_mono hVCondition (Finset.subset_union_right.trans hsub)
    obtain ⟨maxCoord, free⟩ := hX V I ((I ∪ N₀) \ I) K' g hIDisjointUnion hKDisjointDiff hVDependsOnUnion hRenaming hRecurrence5
    have dot_killing_invariant := maxCoord.mono hI
    have copy : Indep (rename2 g V) (pair2 V (restrictTo I)) := free.mono (fun _ _ e => e) fun _ _ e => Prod.ext (pair_index_mutual_dependence hVDependsOnUnion _ _ e)
      (pair_index_mutual_dependence ((PrimeCoordinates.Locality.restrict_dependsOn I).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    refine ⟨Γ × Γ, pair2 (rename2 g V) V, w ⊞₂ g • w, (copy.box_assoc2 hRecurrence5).1, fun h hWeightCondition2 hh => ?_, fun g' hSameOrbit =>
      (hSumHeight (A.upper_companion Q) V I₀ w δ (hRecurrence5.mono (fun _ _ e => e) sub) hfix hDistinct8).2 g g' dot_killing_invariant hSameOrbit (copy.mono (fun _ _ e => e)
        fun _ _ e => Prod.ext (congrArg Prod.fst e :) (sub _ _ (congrArg Prod.snd e))), ?_⟩
    · have hA : rename2 h (rename2 g V) = rename2 g V := congrArg (fun F : SampleDomain → Γ × Γ => fun ω => (F ω).1) hh
      have hB : rename2 h V = V := congrArg (fun F : SampleDomain → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hWeightCondition2 hB
      have hMain : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) ((dot_killing_invariant.inv2.mul hWeightCondition2).mul dot_killing_invariant) (by
          change rename2 g⁻¹ (rename2 h (rename2 g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := EquivariantModel.actOn_add (A.upper_companion Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, hMain]
    · have hAddDistBound := MetricCone.dist_box_eq_of_compatible (A.restrictValue Q y) (g • A.restrictValue Q y) w (g • w)
      have b1 := _root_.dist_smul g (A.restrictValue Q y) w
      have hDistTriangle := dist_triangle (A.restrictValue Q (y ⊞₂ g • y)) (A.restrictValue Q y ⊞₂ g • A.restrictValue Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, hFixed54⟩ := hT S y (h • y) hSetAux (activeKeysBounded_smul S hSetAux h)
    obtain ⟨P, hPMem, ⟨Γ, V, x, hRecurrence5, hfix, hDistinct8, hdist⟩, -, -, hPointCondition, -⟩ :=
      hK.exists_of_lt_card (hK.and hTranslate2 hFixed54) hApply
    rw [hReduceSmul P h] at hPointCondition
    have hx := (hSumHeight (A.upper_companion P) V I₀ x δ (hRecurrence5.mono (fun _ _ e => e) sub) hfix hDistinct8).1 h hWeightCondition2
    have a1 := dist_triangle4 (A.restrictValue P y) x (h • x) (h • A.restrictValue P y)
    have b1 := _root_.dist_smul h x (A.restrictValue P y)
    have hDistSymm := dist_comm x (A.restrictValue P y)
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates
