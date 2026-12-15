/- Reading edition
Builds the subsystem consisting of subobjects approximable by those generated from a given
family, shows it is again a complete measured system, and proves homomorphisms agreeing on
generators agree everywhere.
-/

module

public import P.Auxiliary.R.RankPreservingGroupActions
import P.Auxiliary.D.DimensionHomomorphismsFromGenerators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R]
def approxClosure (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, SubmoduleModel.Generated 𝒰 ι B ∧ ValuedLattice.dist2 A B < ε}
theorem isSubmoduleSystem_approxClosure (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) : IsSubmoduleSystem R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.approxClosure 𝒰 ι} :=
  (closure_isClosedFamily (SubmoduleModel.generated_isClosedFamily 𝒰)).isSubmoduleSystem
def closureSystem (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleModel.{u} R :=
  SubmoduleModel.of_dist_le2 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈
      M.approxClosure 𝒰 ι}) (isSubmoduleSystem_approxClosure M 𝒰)
theorem isMeasuredSystem_closure (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) :
    IsMeasuredSystem (closureSystem M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  subsystem_isMeasuredSystem (closure_isClosedFamily (SubmoduleModel.generated_isClosedFamily 𝒰))
theorem isStrictCompleteFinite_closure (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) : IsStrictCompleteFinite
    (MeasuredSystem.of_dist_le2 (closureSystem M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1,
        B.2.1⟩) (isMeasuredSystem_closure M 𝒰)) :=
  subsystem_isStrictCompleteFinite (closure_isClosedFamily (SubmoduleModel.generated_isClosedFamily 𝒰)) fun _ _ =>
      (ValuedLattice.valClosure_idem _).le
def gen (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) : FiniteRankModel.{u} R := FiniteRankModel.of_dist_le2
  (MeasuredSystem.of_dist_le2 (closureSystem M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (isMeasuredSystem_closure M 𝒰))
  (isStrictCompleteFinite_closure M 𝒰)
def closureInclusion (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toSubmoduleModel.Hom M.toSubmoduleModel where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  mapComm _ _ := rfl
  comapComm _ _ := rfl
section Gen
variable {M : FiniteRankModel.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem closureInclusion_preserves : PreservesDim (M.closureInclusion 𝒰) := fun _ _ _ => rfl
theorem generated_mem_approxClosure {A : M.Sub ι} (h : SubmoduleModel.Generated 𝒰 ι A) : A ∈ M.approxClosure 𝒰 ι :=
    ValuedLattice.subset_valClosure _ h
theorem range_inclusion_eq_approxClosure : Set.range ((M.closureInclusion 𝒰).app ι) = M.approxClosure 𝒰 ι :=
  (closure_isClosedFamily (SubmoduleModel.generated_isClosedFamily 𝒰)).range_projection_eq
private theorem exists_preimage_generator : ∀ U ∈ 𝒰, ∃ V ∈ (M.closureInclusion 𝒰).app Unit ⁻¹' 𝒰,
    (M.closureInclusion 𝒰).app Unit V = U := by
  intro U hU
  obtain ⟨V, rfl⟩ := range_inclusion_eq_approxClosure.ge (generated_mem_approxClosure (.gen hU))
  exact ⟨V, hU, rfl⟩
theorem approxClosure_preimage_eq_univ : (M.gen 𝒰).approxClosure ((M.closureInclusion 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => by
    obtain ⟨B, hB, d⟩ := range_inclusion_eq_approxClosure.le ⟨A, rfl⟩ ε hε
    obtain ⟨B', hB', rfl⟩ := (M.closureInclusion 𝒰).exists_generated_preimage exists_preimage_generator hB
    exact ⟨B', hB', by rwa [closureInclusion_preserves.dist2] at d⟩
theorem approxClosure.closure_subset2 : ValuedLattice.valClosure (M.approxClosure 𝒰 ι) ⊆ M.approxClosure 𝒰 ι :=
    (ValuedLattice.valClosure_idem _).le
theorem approxClosure.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.approxClosure 𝒱 Unit) :
    M.approxClosure 𝒰 ι ⊆ M.approxClosure 𝒱 ι := fun _ hA =>
  approxClosure.closure_subset2 fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨B, (closure_isClosedFamily (SubmoduleModel.generated_isClosedFamily 𝒱)).mem_of_generated h hB, d⟩
theorem approxClosure.map_mem2 {N : FiniteRankModel.{u} R} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ :
    PreservesDim φ) {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.approxClosure 𝒱 Unit) {A : M.Sub ι} (hA : A ∈ M.approxClosure 𝒰 ι) : φ.app ι A ∈ N.approxClosure 𝒱 ι :=
  approxClosure.mono (𝒰 := φ.app Unit '' 𝒰) (Set.forall_mem_image.2 h) fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨_, φ.generated_app (fun _ hU => .gen (Set.mem_image_of_mem _ hU)) hB, (hφ.dist2 A B).trans_lt d⟩
theorem approxClosure.eq_on_approxClosure {N : FiniteRankModel.{u} R} {φ ψ : M.toSubmoduleModel.Hom N.toSubmoduleModel}
    (hφ : PreservesDim φ) (hψ : PreservesDim ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.approxClosure 𝒰 ι) : φ.app ι A = ψ.app ι A := by
  refine ValuedLattice.eq_of_valDist_eq_zero (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε =>
      ?_) (ValuedLattice.valDist_nonneg ..))
  obtain ⟨B, hB, d⟩ := hA (ε / 2) (half_pos hε)
  have hLift := ValuedLattice.valDist_triangle (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.dist2, φ.app_eq_of_eq_on_generators h hB, hψ.dist2, ValuedLattice.valDist_comm B] at hLift
  linarith
theorem range_filtrationMap_eq :
    Set.range (mapFiltration (M.closureInclusion 𝒰) (closureInclusion_preserves Unit)) = {y | ∀ a,
        y.step a ∈ M.approxClosure 𝒰 Unit} := by
  rw [← range_inclusion_eq_approxClosure]
  exact Filtration2.range_map_eq _ (closureInclusion_preserves Unit) (M.closureInclusion 𝒰).app_top (M.closureInclusion 𝒰).app_inf
theorem GroupAction2.exists_restricted_action {G : Type} [Group G] (a : GroupAction2 G M) (h : ∀ g, ∀ U ∈ 𝒰,
    (a.hom g).app Unit U ∈ M.approxClosure 𝒰 Unit) :
    ∃ b : GroupAction2 G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.closureInclusion 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.closureInclusion 𝒰).app ι A) := by
  let b : G → (M.gen 𝒰).toSubmoduleModel.Hom (M.gen 𝒰).toSubmoduleModel := fun g =>
    (closure_isClosedFamily (SubmoduleModel.generated_isClosedFamily 𝒰)).lift ((a.hom g).comp (M.closureInclusion 𝒰)) fun _ _ A =>
      approxClosure.map_mem2 (a.hom_preserves_rank g) (h g) (range_inclusion_eq_approxClosure.le (Set.mem_range_self A))
  have hb : ∀ g ι [Fintype ι] A,
      (M.closureInclusion 𝒰).app ι ((b g).app ι A) = (a.hom g).app ι ((M.closureInclusion 𝒰).app ι A) := fun _ _ _ _ => rfl
  refine ⟨⟨⟨b, fun ι _ A => closureInclusion_preserves.app_injective2 ?_, fun g g' ι _ A => closureInclusion_preserves.app_injective2 ?_⟩,
    fun g ι _ A => ?_⟩, hb⟩
  · rw [hb, a.one]
  · rw [hb, hb, hb, a.mul]
  · rw [← closureInclusion_preserves, hb, a.size2, closureInclusion_preserves]
end Gen
theorem exists_complex_curve_evaluation {T : Type} (M N : FiniteRankModel.{u} R) (U : Option T → M.Sub Unit) (V : Option T → N.Sub Unit)
    (hU : U none = ⊤) (hV : V none = ⊤) (hgen : ∀ (ι : Type) [Fintype ι], M.approxClosure (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (U (a i))) =
      size2 (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toSubmoduleModel.Hom N.toSubmoduleModel, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), size2 (M := N) (φ.app ι A) = size2 A :=
  exists_hom_of_dense_generators hU hV h hgen
theorem hom_ext_of_generates {M N : FiniteRankModel.{u} R} {𝒰 : Set (M.Sub Unit)} (hgen : ∀ (ι : Type) [Fintype ι],
    M.approxClosure 𝒰 ι = Set.univ)
    {φ ψ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : PreservesDim φ) (hψ : PreservesDim ψ) (h : ∀ U ∈ 𝒰,
        φ.app Unit U = ψ.app Unit U) :
    φ = ψ := SubmoduleModel.Hom.ext fun ι _ _ => approxClosure.eq_on_approxClosure hφ hψ h (by rw [hgen]; trivial)
theorem exists_lifted_group_action {T G : Type} [Group G] [MulAction G T] (M : FiniteRankModel.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.approxClosure (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) ((a i).elim ⊤ U)) =
      size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : GroupAction2 G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have gen : ∀ (ι : Type) [Fintype ι], M.approxClosure (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (approxClosure.mono (Set.range_subset_iff.2 fun j =>
      generated_mem_approxClosure (.gen ⟨some j, rfl⟩))))
  choose φ hφ eval_pairing_cancels using fun g : G => exists_complex_curve_evaluation M M (fun o =>
      o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j))
    rfl rfl gen (h g)
  have app : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hφ g (some j)
  have one : φ 1 = SubmoduleModel.Hom.id2 _ := hom_ext_of_generates hgen (eval_pairing_cancels 1) (PreservesDim.id2 M)
    (Set.forall_mem_range.2 fun j => by rw [app, one_smul, SubmoduleModel.Hom.id_app2])
  have mul : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    hom_ext_of_generates hgen (eval_pairing_cancels _) (PreservesDim.comp (eval_pairing_cancels g') (eval_pairing_cancels g))
      (Set.forall_mem_range.2 fun j => by rw [SubmoduleModel.Hom.comp_app2, app, app, app, mul_smul])
  exact ⟨⟨⟨φ, fun _ _ _ => by rw [one, SubmoduleModel.Hom.id_app2], fun _ _ _ _ _ => by rw [mul,
      SubmoduleModel.Hom.comp_app2]⟩, eval_pairing_cancels⟩, app⟩
end FiniteRankModel

end AuxiliaryTheory
