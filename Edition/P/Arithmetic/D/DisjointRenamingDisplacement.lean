/- Reading edition
Uses finite generation to construct a renaming onto disjoint coordinates whose squared
displacement equals twice the squared norm of the centered filtration.
-/

import P.Arithmetic.B.BoundedFiberReductionStatements
import P.Auxiliary.E.EquivariantFiltrationModelErgodicity
import P.Auxiliary.I.IndependentFamiliesAndDistanceAddition
import P.Auxiliary.I.IndependentPartitionSupportRenaming
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.P.PartitionPathRenamingInvariance

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.HasBoundedFibers.isWindowWeight.AvoidsZeroDirection
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone CompleteCATZeroSpace ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.HasBoundedFibers

section Copy
variable {K : Type} [Field K]

def GeneratedBySupportedSteps (A : EquivariantModel K) (I : Finset CoordSlot) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 A.F I) ι S

theorem GeneratedBySupportedSteps.mono {A : EquivariantModel K} {I J : Finset CoordSlot} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : GeneratedBySupportedSteps A I S) (le : I ⊆ J) : GeneratedBySupportedSteps A J S :=
  SubmoduleModel.Generated.mono (𝒰 := supportedSteps PartitionPath.IsAdapted2 A.F I) (𝒱 := supportedSteps PartitionPath.IsAdapted2 A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.mono2 le, e⟩) h

theorem eventually_generated {A : EquivariantModel K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Generated S) :
    ∃ I, GeneratedBySupportedSteps A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, GeneratedBySupportedSteps A I S) →
      (∃ I, GeneratedBySupportedSteps A I T) →
      ∃ I, GeneratedBySupportedSteps A I S ∧ GeneratedBySupportedSteps A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a

theorem exists_disjoint_translate_dist_sq_eq_twice_norm (A : EquivariantModel K) (prod : DisjointDimensionProduct PartitionPath.IsAdapted2 A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (cmFieldPropertiesProof : ∀ a, A.Generated (y.step a)) (mean : y.mean2 = 0)
    (N : Finset CoordSlot) :
    ∃ (g : AuxiliaryTheory.finiteRenamingGroup CoordSlot) (I I' : Finset CoordSlot), N ⊆ I ∧ Disjoint I I' ∧ (agreeOn I).move g.1 = agreeOn I' ∧
      dist y (A.modularAction g y) ^ 2 = 2 * MetricCone.norm2 y ^ 2 := by
  choose! J hIndexJ using fun (S : A.M.Sub Unit) (hS : A.Generated S) => eventually_generated hS
  obtain ⟨I', g, hd, -, hIDisjoint, hIAux⟩ := PartitionRenaming.exists_disjoint_support_renaming (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, GeneratedBySupportedSteps A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (hIndexJ _ (cmFieldPropertiesProof a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have hStep : ∀ a, GeneratedBySupportedSteps A I' ((A.modularAction g y).step a) := fun a =>
    (A.act.hom g).generated_app (𝒰 := supportedSteps PartitionPath.IsAdapted2 A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move hIDisjoint hIAux, e ▸ A.act_filtration_step g x b hx⟩) (on a)
  have zero : ∀ I a, GeneratedBySupportedSteps A I ((0 : A.M.F).step a) := fun I a => by
    rw [Filtration2.zero_step]
    split_ifs
    exacts [SubmoduleModel.Generated.top _, SubmoduleModel.Generated.bot _]
  have eventually_low_gap_top := FiniteRankModel.Indep.dist_sum_sq_eq_add (prod.linear_independent_of_cover hd) (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _) A.mass on
      (zero _)
    (zero _) hStep (mean.trans Filtration2.first_moment_eq_zero2.symm)
  rw [box_zero, zero_box, dist_comm 0, ← MetricCone.norm2, ← MetricCone.norm2, ← inner_self (A.modularAction g y), A.inner_actOn,
      inner_self] at eventually_low_gap_top
  exact ⟨g, _, I', Finset.subset_union_right, hd, hIDisjoint, eventually_low_gap_top.trans (two_mul _).symm⟩

end Copy

theorem dependsOn_rename {Γ : Type} {g : finiteRenamingGroup} {I I' N : Finset CoordSlot} (hN : N ⊆ I)
    (mv : (agreeOn I).move g.1 = agreeOn I') (E : SampleDomain → Γ) (hE : DependsOn E (N : Set CoordSlot)) :
    DependsOn (rename2 g E) (I' : Set CoordSlot) := by
  intro ω ω' e
  have h1 : (agreeOn I') ω ω' := PartitionPathRenaming.agree_on_iff.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := PartitionPathRenaming.agree_on_iff.1 (PartitionPathRenaming.move_iff.1 h1)
  exact hE fun n hn => h2 n (hN hn)

theorem exists_disjoint_move : DisjointMove := by
  intro A y hy N
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have hStepsFinite : (Set.range y.center2.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.mean2, rfl⟩)
  have words' : ∀ a, A.toEquivariantModel.Generated (y.center2.step a) := fun a => hy.2 (a - -y.mean2)
  obtain ⟨g, I, I', hN, hd, mv, eventually_low_gap_top⟩ :=
    exists_disjoint_translate_dist_sq_eq_twice_norm A.toEquivariantModel A.prod hStepsFinite words' (Filtration2.degree_truncation hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => dependsOn_rename hN mv E hE⟩
  have hCentered : (A.modularAction g y).center2 = A.modularAction g y.center2 := by
    show (A.modularAction g y).translate2 (-(A.modularAction g y).mean2) = A.modularAction g (y.translate2 (-y.mean2))
    rw [A.toEquivariantModel.degree_actOn, A.toEquivariantModel.actOn_shift]
  show dist y (A.modularAction g y) ^ 2 = 2 * norm2 y.center2 ^ 2
  rw [Filtration2.dist_sq_eq_truncation_add_degree hm, hCentered, A.toEquivariantModel.degree_actOn, sub_self, zero_pow two_ne_zero, add_zero]
  exact eventually_low_gap_top

theorem disjoint_move_reduction : DisjointMoveReduction := fun _ _ => exists_disjoint_move

end ArithmeticCore.E.HasBoundedFibers.isWindowWeight.AvoidsZeroDirection
