/- Reading edition
Proves that generated subobjects from disjoint nonempty index sets have dimension of their
product equal to the product of dimensions. This establishes the disjoint dimension
product property for adapted families.
-/

module

public import P.Auxiliary.L.LimitConstructionInterface
import P.Auxiliary.D.DisjointPartitionPathApproximation
import P.Auxiliary.L.LatticeExprOperationsAndLimits

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone FiniteRankModel

namespace PointModel
variable {m : PointModel CoordSlot} {J : Functional CoordSlot} {Δ : ℕ → Functional CoordSlot} (hIndexJ :
    m.tendstoFunctional J) (h : importedIsModel PartitionPath.IsAdapted2 J Δ)
  {M : FiniteRankModel.{0} ℚ} {F : PartitionPath CoordSlot → M.F} (r : DegreeCompatible PartitionPath.IsAdapted2 J M F)
include hIndexJ h r

theorem tendstoFunctional.dim_product_disjoint {I I' : Finset CoordSlot} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleModel.Generated
        (supportedSteps PartitionPath.IsAdapted2 F I) ι S)
    (hT : SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 F I') κ T) : size2 (M :=
        M) (S.vectorTimesRow T) = size2 S * size2 T := by
  have B : ∀ n : ℕ, IndependentTransfer (m.cmFieldPropertiesProof I) (m.cmFieldPropertiesProof I') (m.top I)
      (m.top I') n (1 / (n + 1)) := fun n =>
    (nonempty_independentTransfer m.mass (m.prod.linear_independent_of_cover hd) (SubmoduleModel.closed_generated _)
        (SubmoduleModel.closed_generated _) (m.top_steps_generated I)
      (m.top_steps_generated I') (m.degree_top_eq_zero I) (m.degree_top_eq_zero I') (m.top_singleton_mass_eq_zero hI)
          (m.top_singleton_mass_eq_zero hI') n (by positivity)).some
  let Q : PartitionPath CoordSlot → Prop := fun x => x.Adapted2 I ∨ x.Adapted2 I'
  have chain : ∀ {x : PartitionPath CoordSlot} {I₀}, x.Adapted2 I₀ → ∀ᶠ n : ℕ in atTop, (x.lift (n : ℝ≥0) I₀).ImportedChain :=
    fun hx => tendsto_natCast_atTop_atTop.eventually hx.eventually_admissible_lift
  refine transfer_of_tendsto_dim_eval (l := atTop) (U := fun n => stepAt Q (approx (B n))) (V := stepAt Q F)
    (r.tendsto_dim_of_limit finite_support_chain_closure h atTop Q (fun x hx => hx.elim (⟨I, ·⟩) (⟨I',
        ·⟩)) (.inl PartitionPath.supported_zero)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => approx_topPath (B n))
      (hIndexJ.tendsto_approx_scheme_value hd B))
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep)
    (p := fun a => a.1.1.Adapted2 I) (p' := fun a => a.1.1.Adapted2 I')
    (fun a ha => (chain ha).mono fun n hn => approx_steps_left (B n) ha hn a.2)
    (fun a ha => (chain ha).mono fun n hn => approx_steps_right (B n) hd ha hn a.2) (hS.mono ?_) (hT.mono ?_)
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, a), hx⟩, rfl⟩
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, a), hx⟩, rfl⟩

theorem tendstoFunctional.disjointDimensionProduct : DisjointDimensionProduct PartitionPath.IsAdapted2 F := by
  intro I I' hd ι κ _ _ S T hS hT
  have : Infinite CoordSlot := inferInstanceAs (Infinite (ℕ × ℕ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I ∪ I')
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (insert n (I ∪ I'))
  have hFinsetMemberSpec : ∀ (I : Finset CoordSlot) (n : CoordSlot), ∀ U ∈ supportedSteps PartitionPath.IsAdapted2 F I,
      SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 F (insert n I)) Unit U := by
    rintro I n _ ⟨x, a, hx, hI, rfl⟩
    exact .gen ⟨x, a, hx, hI.mono2 (Finset.subset_insert n I), rfl⟩
  refine hIndexJ.dim_product_disjoint h r ?_ (Finset.insert_nonempty n I) (Finset.insert_nonempty n' I')
    (hS.mono (hFinsetMemberSpec I n)) (hT.mono (hFinsetMemberSpec I' n'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn hn'
  simp [hd, hn.2, hn'.1, hn'.2.1]

end PointModel
end AuxiliaryTheory
