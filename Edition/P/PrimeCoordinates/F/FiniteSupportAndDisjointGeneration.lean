/- Reading edition
Proves how coordinate agreement relations transform under renaming and approximates
filtrations by finite step families generated on finitely many coordinates.
-/

module

public import P.PrimeCoordinates.P.PartitionElementsAndEntropy
public import P.Auxiliary.C.ClosedSublatticesOfFiltrationSteps
public import P.Auxiliary.E.EndomorphismStabilityAndCellSplitting
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type}

theorem agree_on_sdiff (A I : Finset CoordSlot) : agreeOn (A \ I) = agreeOn A ⊔ agreeOff I := by
  refine le_antisymm (fun a b e => ?_) (sup_le (PartitionPathRenaming.agree_on_antitone Finset.sdiff_subset)
      PartitionPathRenaming.agree_off_le_agree_on_sdiff)
  refine (agreeOn A ⊔ agreeOff I).trans' (y := fun n => if n ∈ A then a n else b n)
    (le_sup_left (a := agreeOn A) (PartitionPathRenaming.agree_on_iff.2 fun n hn => (ite_eq_left hn).symm))
    (le_sup_right (b := agreeOff I) (PartitionPathRenaming.agree_off_iff.2 fun n hn => ?_))
  split_ifs with h
  exacts [PartitionPathRenaming.agree_on_iff.1 e n (Finset.mem_sdiff.2 ⟨h, hn⟩), rfl]
theorem agree_off_sdiff (A I : Finset CoordSlot) : agreeOff (A \ I) = agreeOn I ⊓ agreeOff A := by
  refine le_antisymm (le_inf (fun a b e => PartitionPathRenaming.agree_on_iff.2 fun n hn =>
      PartitionPathRenaming.agree_off_iff.1 e n (by simp [hn]))
    (PartitionPathRenaming.agree_off_mono Finset.sdiff_subset)) fun a b e => PartitionPathRenaming.agree_off_iff.2 fun n hn => ?_
  by_cases hI : n ∈ I
  exacts [PartitionPathRenaming.agree_on_iff.1 e.1 n hI, PartitionPathRenaming.agree_off_iff.1 e.2 n fun hA =>
      hn (Finset.mem_sdiff.2 ⟨hA, hI⟩)]
theorem agreeOn_union (I J : Finset CoordSlot) : agreeOn (I ∪ J) = agreeOn I ⊓ agreeOn J :=
  Setoid.ext fun _ _ => PartitionPathRenaming.agree_on_iff.trans (Finset.forall_mem_union.trans
      (and_congr PartitionPathRenaming.agree_on_iff PartitionPathRenaming.agree_on_iff).symm)
theorem agree_off_union (I J : Finset CoordSlot) : agreeOff (I ∪ J) = agreeOff I ⊔ agreeOff J := by
  refine le_antisymm (fun a b e => ?_)
    (sup_le (PartitionPathRenaming.agree_off_mono Finset.subset_union_left)
        (PartitionPathRenaming.agree_off_mono Finset.subset_union_right))
  refine (agreeOff I ⊔ agreeOff J).trans' (y := fun n => if n ∈ I then b n else a n)
    (le_sup_left (a := agreeOff I) (PartitionPathRenaming.agree_off_iff.2 fun n hn => (ite_eq_right hn).symm))
    (le_sup_right (b := agreeOff J) (PartitionPathRenaming.agree_off_iff.2 fun n hn => ?_))
  split_ifs with h
  exacts [rfl, PartitionPathRenaming.agree_off_iff.1 e n (by simp [h, hn])]
theorem move_agree_off_of_disjoint {g : RenamingGroup} {I I' : Finset CoordSlot} (hg : Renaming g.1 I') (hd : Disjoint I I') :
    (agreeOff I).move g.1 = agreeOff I := by
  have split : agreeOff I = agreeOn I' ⊓ agreeOff (I ∪ I') := by
    rw [← agree_off_sdiff, Finset.union_sdiff_cancel_right hd]
  rw [split, CoordIndex.move_inf, hg.move_coordinate_relations.1, (hg.mono Finset.subset_union_right).move_coordinate_relations.2]

theorem smul_step (g : RenamingGroup) (y : W.M.F) (t : ℝ) : (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem move_mem_supported_steps {g : RenamingGroup} {J J' : Finset CoordSlot} (h₁ : (agreeOn J).move g.1 = agreeOn J')
    (h₂ : (agreeOff J).move g.1 = agreeOff J') {U : W.M.Sub Unit} (hU : U ∈ supportedSteps PartitionPath.IsAdapted2 W.F J) :
    (W.act.hom g).app Unit U ∈ supportedSteps PartitionPath.IsAdapted2 W.F J' := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, on.move h₁ h₂, W.act_filtration_step g x a hx⟩

theorem supported_steps_mono {I J : Finset CoordSlot} (h : I ⊆ J) : supportedSteps PartitionPath.IsAdapted2
    W.F I ⊆ supportedSteps PartitionPath.IsAdapted2 W.F J :=
  fun _ ⟨x, a, hx, on, e⟩ => ⟨x, a, hx, on.mono2 h, e⟩

theorem move_supported_step_eq {g : RenamingGroup} {I J : Finset CoordSlot} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ supportedSteps PartitionPath.IsAdapted2 W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.act_filtration_step g x a hx, on.move_eq_of_disjoint_support hg hd]

theorem IsDisjointGenerated.move {g : RenamingGroup} {I I' : Finset CoordSlot} (h₁ : (agreeOn I').move g.1 = agreeOn I)
    (h₂ : (agreeOff I').move g.1 = agreeOff I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : IsDisjointGenerated W I' S) :
    IsDisjointGenerated W I ((W.act.hom g).app ι S) := by
  refine FiniteRankModel.app_mem_generated_closure (W.hActDim g ι) (𝒰 := disjointGenerators W I') (fun U ⟨J, hd, hU⟩ => ?_) h
  obtain ⟨A, hg⟩ := g.2
  have keep := (hg.mono (Finset.subset_union_left (s₂ := J))).move_coordinate_relations
  refine ⟨(A ∪ J) \ I, Finset.disjoint_sdiff, move_mem_supported_steps (J := (A ∪ J) \ I') ?_ ?_
    (supported_steps_mono (Finset.subset_sdiff.2 ⟨Finset.subset_union_right, hd.symm⟩) hU)⟩
  · rw [agree_on_sdiff, agree_on_sdiff, CoordIndex.move_sup, keep.1, h₂]
  · rw [agree_off_sdiff, agree_off_sdiff, CoordIndex.move_inf, keep.2, h₁]

theorem StepsDisjointGenerated.move {g : RenamingGroup} {I I' : Finset CoordSlot} (h₁ : (agreeOn I').move g.1 = agreeOn I)
    (h₂ : (agreeOff I').move g.1 = agreeOff I) {y : W.M.F} (h : StepsDisjointGenerated W I' y) : StepsDisjointGenerated W I (g • y) :=
  fun t => (h t).move h₁ h₂

theorem approx_closure_step_properties (𝒰 : Set (W.M.Sub Unit)) : IsClosedBoundedSublattice (W.M.approxClosure 𝒰 Unit) :=
  ⟨FiniteRankModel.generated_mem_closure (.top _), FiniteRankModel.generated_mem_closure (.bot _),
      (FiniteRankModel.closed_generatedFamily 𝒰).sup, (FiniteRankModel.closed_generatedFamily 𝒰).inf,
    fun _ => FiniteRankModel.mem_closure_of_approx⟩

theorem steps_disjoint_generated_closed_cone (I : Finset CoordSlot) : IsBoxCone {y | StepsDisjointGenerated W I y} ∧
    IsClosed {y | StepsDisjointGenerated W I y} :=
  have h := approx_closure_step_properties (disjointGenerators W I)
  ⟨⟨h.zero_step, fun c _ => h.smul_step_of_ne_zero c, fun _ hx _ hy => h.box_step_eq_iSup_int hx hy⟩, h.exceptionalSet_isClosed⟩
theorem StepsDisjointGenerated.mono {I J : Finset CoordSlot} {y : W.M.F} (h : StepsDisjointGenerated W I y)
    (hIndexJ : J ⊆ I) : StepsDisjointGenerated W J y :=
  fun t => FiniteRankModel.generated_closure_mono (𝒰 := disjointGenerators W I) (fun _ hU => hU.imp fun _ hU =>
      ⟨hU.1.mono_left hIndexJ, hU.2⟩) (h t)
theorem StepsDisjointGenerated.g {I I' : Finset CoordSlot} {y : W.M.F} (h : StepsDisjointGenerated W I y) {g :
    RenamingGroup} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : StepsDisjointGenerated W I (g • y) :=
  h.move (hg.move_eq_of_disjoint_support hd.symm le_rfl) (move_agree_off_of_disjoint hg hd)
theorem supported_of_steps_in_approx_closure {I : Finset CoordSlot} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.approxClosure (supportedSteps PartitionPath.IsAdapted2 W.F I) Unit) : SupportedOn I y := fun g _ hg hd =>
  Filtration2.ext (funext fun t =>
    FiniteRankModel.app_eq_of_fix_generators (W.hActDim g Unit) (fun _ hU => move_supported_step_eq hg hd.symm hU) (h t))
theorem supported_of_adapted_path {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.Adapted2 I) :
    SupportedOn I (W.F x) := fun g _ hg hd => by
  rw [smul_F_of_adapted g ⟨I, h⟩, h.move_eq_of_disjoint_support hg hd.symm]

theorem exists_finite_support_generated {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : SubmoduleModel.Generated W.basicSubs ι S) :
    ∃ I, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 W.F I) ι S := by
  have mono : ∀ {ι : Type} [Fintype ι] {S : W.M.Sub ι} {I J : Finset CoordSlot}, I ⊆ J →
      SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 W.F I) ι S →
          SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 W.F J) ι S :=
    fun hIJ => SubmoduleModel.Generated.mono fun _ hU => .gen (supported_steps_mono hIJ hU)
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).inf (mono Finset.subset_union_right b)⟩
  | sup _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).sup (mono Finset.subset_union_right b)⟩
  | map t _ a => exact a.imp fun _ a => a.map t
  | comap t _ a => exact a.imp fun _ a => a.comap t

variable [W.IsDense]
theorem exists_generated_close {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, SubmoduleModel.Generated W.basicSubs ι T ∧ ValuedLattice.dist2 S T < ε :=
  (EquivariantModel.IsDense.dense (W := W) ι).ge (Set.mem_univ S) ε hε
theorem exists_finite_generated_step_approx (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset CoordSlot) (y' : W.M.F), dist y y' ≤ ε ∧
    (Set.range y'.step).Finite ∧ ∀ t, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 W.F I) Unit (y'.step t) := by
  obtain ⟨z, hd, fin, hDenseWitness⟩ := Metric.dense_iff.1 (Filtration2.dense_finite_valued (𝒟 :=
      {S | SubmoduleModel.Generated W.basicSubs Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) fun S _ => exists_generated_close S) y ε hε
  have on : ∀ S ∈ fin.toFinset, ∃ I, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 W.F I) Unit S := fun S hS => by
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 hS
    exact exists_finite_support_generated (hDenseWitness t)
  choose! I hI using on
  refine ⟨fin.toFinset.biUnion I, z, (Metric.mem_ball'.1 hd).le, fin, fun t => ?_⟩
  have mem : z.step t ∈ fin.toFinset := fin.mem_toFinset.2 ⟨t, rfl⟩
  exact (hI _ mem).mono fun _ hU => .gen (supported_steps_mono (Finset.subset_biUnion_of_mem I mem) hU)
theorem SupportedOn.agreeOff {I I' : Finset CoordSlot} {y : W.M.F} (h : SupportedOn I y) (hd : Disjoint I' I) :
    StepsDisjointGenerated W I' y := by
  intro t ε hε
  obtain ⟨T, hT, hStepApprox⟩ := exists_generated_close (y.step t) hε
  obtain ⟨J, hIndexJ⟩ := exists_finite_support_generated hT
  obtain ⟨σ, size, hDisjoint, hInvolution, fix⟩ := exists_disjoint_copy_involution I' (I ∪ J)
  obtain ⟨g, hg, -, move⟩ := exists_renaming_of_index_perm σ (fun n => congrArg (· + 2) (size n)) _ fix
  let γ : RenamingGroup := ⟨g, _, hg⟩
  have hy : γ • y = y := h γ _ hg (Finset.disjoint_union_right.2 ⟨hd.symm, hInvolution.symm.mono_left (by grind)⟩)
  have hJ' : Disjoint I' (J.image σ) := Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    refine Finset.disjoint_left.1 hInvolution (Finset.mem_image_of_mem σ hn) ?_
    rw [← Equiv.Perm.mul_apply, hDisjoint, Equiv.Perm.one_apply]
    grind
  refine ⟨(W.act.hom γ).app Unit T, (W.act.hom γ).generated_app (fun U hU => .gen ?_) hIndexJ, ?_⟩
  · exact ⟨_, hJ', move_mem_supported_steps (move J).1 (move J).2 hU⟩
  · rw [← hy, smul_step]
    exact (FiniteRankModel.dist_app_le (W.hActDim γ Unit) _ _).trans_lt hStepApprox

end AuxiliaryTheory.PrimeCoordinates
