/- Reading edition
Uses eventual monotonicity of integrated column dimension and boundedness of auxiliary
functionals to construct limits that transfer model properties to adapted paths.
-/

module

public import P.Auxiliary.S.SupportIndependentPathLiftLimits

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PathLiftLimits
open PartitionPath MetricCone

variable {N : Type} [SizedIndex N] [DecidableEq N] (m : PointModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : Scheme2 N ρ κ}

theorem integratedColumnDimension_up_le (hs : s.IsStandard PartitionPath.ImportedChain) (on : s.On2 I) (η : ℝ≥0) :
    integratedColumnDimension m.F (up η I s) ≤ integratedColumnDimension m.F s := by
  have mean := (m.rep.state_comparison_of_same_subset admissible_chain_closure m.isModelIff (admissible_F (I := I) le_rfl)).1
  have hEstimate37 := antitone_profileIntegral_scaled_add m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [MetricCone.zero_smul2, zero_box, ← fun i => m.map_lift_eq_box (hs.1 i) (on i)] at hEstimate37
  rwa [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral]

structure HoldsAbove (scale6 : ℝ) (I : Finset N) {κ : Type} (x : κ → PartitionPath N) : Prop where
  nonneg : 0 ≤ scale6
  on : ∀ i, (x i).Adapted2 I
  chain : ∀ ϱ, scale6 ≤ ϱ → ∀ i, ((x i).lift ϱ I).ImportedChain

theorem exists_holdsAbove {κ : Type} [Finite κ] {x : κ → PartitionPath N} (on : ∀ i, (x i).Adapted2 I) : ∃ scale6,
    HoldsAbove scale6 I x :=
  let ⟨scale6, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).eventually_admissible_lift))
  ⟨scale6, (h scale6 le_rfl).1, on, fun ϱ hGammaLe10 => (h ϱ hGammaLe10).2⟩

theorem antitoneOn_integratedColumnDimension_up {scale6 : ℝ} (h : HoldsAbove scale6 I s.x) (hWitness : HasStandardBasisColumns s.v) :
    AntitoneOn (fun ϱ => integratedColumnDimension m.F (up ϱ I s)) (Set.Ici scale6) := fun ϱ hGammaLe10 σ _ le => by
  have hEstimate37 := integratedColumnDimension_up_le m (s := up ϱ I s) ⟨h.chain ϱ hGammaLe10, hWitness⟩ (fun i =>
      (h.on i).lift (h.nonneg.trans hGammaLe10))
    (σ - ϱ).toNNReal
  simpa only [Scheme2.mapPaths, fun i => (h.on i).lift_lift, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using hEstimate37

variable {m} {f : Functional N}

theorem exists_bounds_up_of_nestedPowerBound (hf : NestedPowerBound PartitionPath.ImportedChain
    (integratedColumnDimension m.F) f) {scale6 : ℝ} (h : HoldsAbove scale6 I s.x) (hWitness :
    HasStandardBasisColumns s.v) :
    ∃ a b, ∀ ϱ, scale6 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id hWitness
  refine ⟨∑ j, s.β (c j), integratedColumnDimension m.F (up scale6 I s), fun ϱ hGammaLe10 => ?_⟩
  have valid : (up ϱ I s).IsStandard PartitionPath.ImportedChain := ⟨h.chain ϱ hGammaLe10, hWitness⟩
  exact ⟨hf.additionLawsExistIff.sum_weights_le_of_identity_columns _ c valid hc,
    (hf.le _ valid).trans (antitoneOn_integratedColumnDimension_up m h hWitness Set.self_mem_Ici hGammaLe10 hGammaLe10)⟩

theorem integratedColumnDimension_lift_limit (m : PointModel N) : IsLiftLimit atTop (integratedColumnDimension m.F)
    (liftLimit atTop (integratedColumnDimension m.F)) := by
  refine isLiftLimit_of_exists_tendsto le_rfl m.isModelIff.additionLawsExistIff fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨scale6, h⟩ := exists_holdsAbove on
  obtain ⟨a, b, bounds2⟩ := exists_bounds_up_of_nestedPowerBound m.isModelIff.nestedBound_self h hs.2
  have anti : Antitone fun ϱ => integratedColumnDimension m.F (up (max ϱ scale6) I s) := fun ϱ σ le =>
    antitoneOn_integratedColumnDimension_up m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (bounds2 _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop scale6] with ϱ hGammaLe10
    rw [max_eq_left hGammaLe10]

theorem ultrafilter_limit_of_nestedPowerBound (hf : NestedPowerBound PartitionPath.ImportedChain
    (integratedColumnDimension m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    IsLiftLimit 𝒰 f (liftLimit 𝒰 f) := by
  refine isLiftLimit_of_exists_tendsto h𝒰 hf.additionLawsExistIff fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨scale6, h⟩ := exists_holdsAbove on
  obtain ⟨a, b, bounds2⟩ := exists_bounds_up_of_nestedPowerBound hf h hs.2
  exact ⟨_, tendsto_ultrafilterLimit_of_bounded 𝒰 (h𝒰 ((eventually_ge_atTop scale6).mono fun ϱ hGammaLe10 =>
    abs_le_max_abs_abs (bounds2 ϱ hGammaLe10).1 (bounds2 ϱ hGammaLe10).2))⟩

namespace IsLiftLimit
variable {J J' : Functional N} {Δ : ℕ → Functional N} (lim : IsLiftLimit atTop J J') (h : importedIsModel PartitionPath.ImportedChain J Δ)
include lim h

theorem scale_transfer_props {ξ : ℝ} (hξ : 0 < ξ) (hs : s.IsStandard IsAdapted2) : J' (s.scale_transfer_props ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := exists_on hs
  have hScaledTendsto := (lim.tendsto (s := s.scale_transfer_props ξ) ⟨fun i => finite_support_chain_closure.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).scale_transfer_props hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (hScaledTendsto.congr' ((eventually_standard_up hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, Scheme2.scale_transfer_props, Scheme2.mapPaths, scale_lift hξ]

theorem convexOn_weights (hs : s.IsStandard IsAdapted2) : ConvexOn ℝ Set.univ fun β => J' (s.withShifts β) := by
  obtain ⟨I, on⟩ := exists_on hs
  have hTendstoByBeta := fun β => lim.tendsto (s := s.withShifts β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (hTendstoByBeta _) (((hTendstoByBeta β).const_smul a).add ((hTendstoByBeta β').const_smul b))
    ((eventually_standard_up hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem pair2 {x x' : PartitionPath N} (hc : Comparable3 I x x') (ϑ : ℝ) :
    J' (Scheme2.pair2 x x' ϑ) = ϑ + gaussianHinge (quantileDist I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (isStandard_pair ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (on_pair hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.eventually_admissible_lift, hc.2.1.eventually_admissible_lift, eventually_ge_atTop 0] with ϱ ch ch' hGammaLe10
  rw [up_pair, h.pair I _ _ ϑ ch ch' (hc.lift hGammaLe10).1, (hc.lift hGammaLe10).2]
end IsLiftLimit

theorem importedIsModel_of_lift_limits (m : PointModel N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    importedIsModel IsAdapted2 (liftLimit atTop (integratedColumnDimension m.F)) fun ℓ => liftLimit 𝒰 (m.Δ ℓ) :=
  have lim := integratedColumnDimension_lift_limit m
  have hDimensionLimit : IsLiftLimit 𝒰 (integratedColumnDimension m.F) (liftLimit atTop (integratedColumnDimension m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { additionLawsExistIff := lim.additionLawsExistIff le_rfl m.isModelIff.additionLawsExistIff
    transfer_prime_family_laws := hDimensionLimit.transfer_prime_family_laws h𝒰 m.transfer_prime_family_laws fun _ hℓ =>
        ultrafilter_limit_of_nestedPowerBound (m.isModelIff.nestedBound_at_prime hℓ) h𝒰
    unit := fun _ i q hq => lim.scaleColumn le_rfl fun s => m.isModelIff.unit s i q hq
    scale := fun _ _ hξ hs => lim.scale_transfer_props m.isModelIff hξ hs
    convex := fun _ hs => lim.convexOn_weights m.isModelIff hs
    pair := fun _ _ _ ϑ _ _ hc => lim.pair2 m.isModelIff hc ϑ }

end AuxiliaryTheory.PathLiftLimits
