/- Reading edition
Defines convergence of functionals on transformed systems, transfers height laws and
convexity to limits, and constructs ultrafilter limits using uniform bounds.
-/

module

public import P.Auxiliary.F.FullLimitConstructionConditions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace SystemTransform
variable (W : SystemTransform) {ρ κ ρ' κ' : Type}

theorem map_preserves_admissibility {x : PartitionPath CoordSlot} (h : x.IsAdapted2) : (W.weightedCopies x).IsAdapted2 :=
    let ⟨_, h⟩ := h; ⟨_, W.supported_weighted_copies h⟩

theorem map_system_admissible [DecidableEq ρ] {s : Scheme2 CoordSlot ρ κ} (h : s.IsStandard PartitionPath.IsAdapted2) :
    (s.mapPaths W.weightedCopies).IsStandard PartitionPath.IsAdapted2 := ⟨fun i => W.map_preserves_admissibility (h.1 i), h.2⟩

theorem map_matrix_combine (s : Scheme2 CoordSlot ρ κ) (u : Matrix ρ κ' ℤ) (s' : Scheme2 CoordSlot ρ' κ') :
    (s.glue2 u s').mapPaths W.weightedCopies = (s.mapPaths W.weightedCopies).glue2 u (s'.mapPaths W.weightedCopies) := by
  simp only [Scheme2.glue2, Scheme2.mapPaths, Scheme2.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem map_towerEval (x x' : PartitionPath CoordSlot) (ϑ : ℝ) :
    (Scheme2.pair2 x x' ϑ).mapPaths W.weightedCopies = Scheme2.pair2 (W.weightedCopies x) (W.weightedCopies x') ϑ := by
  simp only [Scheme2.pair2, Scheme2.mapPaths, apply_ite W.weightedCopies]

theorem map_scale2 (s : Scheme2 CoordSlot ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.scale_transfer_props ξ).mapPaths W.weightedCopies = (s.mapPaths W.weightedCopies).scale_transfer_props ξ := by
  simp only [Scheme2.scale_transfer_props, Scheme2.mapPaths, W.weighted_copies_scale hξ]

theorem exists_move_commuting_with_map [DecidableEq ρ] [Fintype κ] {s : Scheme2 CoordSlot ρ κ} (hs :
    s.IsStandard PartitionPath.IsAdapted2)
    {g : Equiv.Perm (Config CoordSlot)} (hg : IsLocalRenaming g) : ∃ g', IsLocalRenaming g' ∧
      (s.mapPaths (PartitionPath.move g)).mapPaths W.weightedCopies = (s.mapPaths W.weightedCopies).mapPaths (PartitionPath.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := PartitionPath.exists_common_support s.x hs.1
  obtain ⟨g', hg', e⟩ := W.exists_move_weighted_copies (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [Scheme2.mapPaths, fun i => e _ ((hI' i).mono2 Finset.subset_union_right)]

theorem map_add_of_disjoint {s : Scheme2 CoordSlot ρ κ} {I I' : Finset CoordSlot} {x' : PartitionPath CoordSlot}
    (hs : s.On2 I) (hx' : x'.Adapted2 I')
    (hd : Disjoint I I') :
    (s.mapPaths fun x => x.add x').mapPaths W.weightedCopies = (s.mapPaths W.weightedCopies).mapPaths fun x =>
        x.add (W.weightedCopies x') := by
  simp only [Scheme2.mapPaths, fun i => W.weighted_copies_add_of_disjoint (hs i) hx' hd]
end SystemTransform

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath CoordSlot → Prop}

private theorem sum_preserves_predicate {s : Scheme2 CoordSlot ρ κ} {s' : Scheme2 CoordSlot ρ' κ'} (h :
    s.IsStandard Q) (h' : s'.IsStandard Q) :
    (s.sum2 s').IsStandard Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [Scheme2.sum2, Scheme2.glue2, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [Scheme2.sum2, Scheme2.glue2, hi]⟩

private theorem diag_preserves_predicate {x : ρ → PartitionPath CoordSlot} (hx : ∀ j, Q (x j)) (β : ρ →
    ℝ) : (Scheme2.diagonal2 x β).IsStandard Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid

structure TransformLimit {I : Type*} (l : Filter I) (W : I → SystemTransform) (f f' : Functional CoordSlot) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Scheme2 CoordSlot ρ κ), s.IsStandard PartitionPath.IsAdapted2 →
    Tendsto (fun i => f (s.mapPaths (W i).weightedCopies)) l (𝓝 (f' s))

namespace TransformLimit
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → SystemTransform} {f f' : Functional CoordSlot} (lim : TransformLimit l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : Scheme2 CoordSlot ρ κ} {s' : Scheme2 CoordSlot ρ' κ'} (hs : s.IsStandard PartitionPath.IsAdapted2)
    (hs' : s'.IsStandard PartitionPath.IsAdapted2)
    (h : ∀ i, f (s.mapPaths (W i).weightedCopies) = f (s'.mapPaths (W i).weightedCopies)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : Scheme2 CoordSlot ρ κ} {s' : Scheme2 CoordSlot ρ' κ'} (hs : s.IsStandard PartitionPath.IsAdapted2)
    (hs' : s'.IsStandard PartitionPath.IsAdapted2)
    (h : ∀ i, f (s.mapPaths (W i).weightedCopies) ≤ f (s'.mapPaths (W i).weightedCopies)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem additionLawsExistIff (h : BoxEstimates PartitionPath.IsAdapted2 f) : BoxEstimates PartitionPath.IsAdapted2 f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (sum_preserves_predicate hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [Scheme2.sum2, SystemTransform.map_matrix_combine]
    exact h.add _ _ ((W i).map_system_admissible hs) ((W i).map_system_admissible hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (diag_preserves_predicate hx β)).congr fun i => h.diag _ β fun j =>
        (W i).map_preserves_admissibility (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hWitness hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).map_system_admissible hs) ((W i).map_system_admissible hs') e e' hWitness fun k k' hk =>
      ⟨congrArg (W i).weightedCopies (hq k k' hk).1, (hq k k' hk).2⟩
  degree_blockSum_ge s u s' hs hs' hb := lim.le (sum_preserves_predicate hs hs') hb fun i => by
    have valid := (W i).map_system_admissible hb
    rw [SystemTransform.map_matrix_combine] at valid
    rw [Scheme2.sum2, SystemTransform.map_matrix_combine, SystemTransform.map_matrix_combine]
    exact h.degree_blockSum_ge _ u _ ((W i).map_system_admissible hs) ((W i).map_system_admissible hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).exists_move_commuting_with_map hs hg
    rw [e, h.move _ g' ((W i).map_system_admissible hs) hg']
  context s A A' x' hs on hx' hOnOther hd := lim.eq ⟨fun k => ⟨_, (on k).add hOnOther hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).map_add_of_disjoint on hOnOther hd]
    exact h.context _ _ _ _ ((W i).map_system_admissible hs) (fun k => (W i).supported_weighted_copies (on k))
        ((W i).map_preserves_admissibility hx')
      ((W i).supported_weighted_copies hOnOther) ((W i).disjoint_copy_support hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.withShifts fun k => s.β k + c) hs).congr fun i => h.raise _ c ((W i).map_system_admissible hs))
    ((lim.tendsto s hs).add_const _)

theorem scale_transfer_props {Δ : ℕ → Functional CoordSlot} (h : importedIsModel PartitionPath.IsAdapted2 f Δ)
    (s : Scheme2 CoordSlot ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.IsStandard PartitionPath.IsAdapted2) : f' (s.scale_transfer_props ξ) = ξ * f' s := by
  have valid : (s.scale_transfer_props ξ).IsStandard PartitionPath.IsAdapted2 := ⟨fun k =>
      finite_support_chain_closure.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).map_scale2 s hξ]
  exact h.scale _ ξ hξ ((W i).map_system_admissible hs)

theorem convexOn_weights {Δ : ℕ → Functional CoordSlot} (h : importedIsModel PartitionPath.IsAdapted2 f Δ) (s :
    Scheme2 CoordSlot ρ κ) (hs : s.IsStandard PartitionPath.IsAdapted2) :
    ConvexOn ℝ Set.univ fun β => f' (s.withShifts β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.withShifts _) hs)
    (((lim.tendsto (s.withShifts β) hs).const_smul a).add ((lim.tendsto (s.withShifts β') hs).const_smul b))
    fun i => (h.convex _ ((W i).map_system_admissible hs)).2 trivial trivial ha hb hab

theorem transfer_prime_family_laws {Δ Δ' : ℕ → Functional CoordSlot} (h : PrimeDefects PartitionPath.IsAdapted2 f Δ)
    (hPrimeComparison3 : ∀ ℓ : ℕ, ℓ.Prime → TransformLimit l W (Δ ℓ) (Δ' ℓ)) : PrimeDefects PartitionPath.IsAdapted2 f' Δ' where
  additionLawsExistIff ℓ hℓ := (hPrimeComparison3 ℓ hℓ).additionLawsExistIff (h.additionLawsExistIff ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (hPrimeComparison3 ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).map_system_admissible hs) ((W i).map_system_admissible hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((hPrimeComparison3 ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i =>
        h.le ℓ hℓ _ ((W i).map_system_admissible hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, hShare, hShareAux⟩ := exists_support_of_tendsto l s.v s.β
      (fun i β => f ((s.withShifts β).mapPaths (W i).weightedCopies)) (fun β => f' (s.withShifts β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.mapPaths (W i).weightedCopies) - Δ ℓ (s.mapPaths (W i).weightedCopies)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.withShifts β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((hPrimeComparison3 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).map_system_admissible hs) P hP)
    exact ⟨sh, w, share, hShare, hShareAux.trans (le_add_of_nonneg_right hε.le)⟩
end TransformLimit

namespace LimitConstruction
variable (P : LimitConstruction) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem exists_uniform_J_bound {s : Scheme2 CoordSlot ρ κ} (hs : s.IsStandard PartitionPath.IsAdapted2) :
    ∃ C, ∀ W : SystemTransform, P.J (s.mapPaths W.weightedCopies) ≤ C := by
  refine ⟨integratedStepDimension s.v (fun _ => (0 : P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have hBound := abs_column_integral_sub_le_sum_dist P.rep.mass hs.2 (fun i => P.F (W.weightedCopies (s.x i))) (fun _ => 0) s.β
  have norm : ∀ i, dist (P.F (W.weightedCopies (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.state_comparison_of_same_subset finite_support_chain_closure P.model (W.map_preserves_admissibility
        (hs.1 i))).2.trans (W.norm_weighted_copies (hs.1 i))
  rw [← P.rep.deg _ (W.map_system_admissible hs), integrated_column_dimension_eq_integral]
  simp only [norm] at hBound
  exact sub_le_iff_le_add'.1 (le_of_abs_le hBound)

theorem exists_uniform_abs_bound {f : Functional CoordSlot} (hf : NestedPowerBound PartitionPath.IsAdapted2 P.J f)
    {s : Scheme2 CoordSlot ρ κ}
    (hs : s.IsStandard PartitionPath.IsAdapted2) : ∃ C, ∀ W : SystemTransform, |f (s.mapPaths W.weightedCopies)| ≤ C := by
  obtain ⟨C, hC⟩ := P.exists_uniform_J_bound hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.additionLawsExistIff.sum_weights_le_of_identity_columns
      _ c (W.map_system_admissible hs) hc)
    ((hf.le _ (W.map_system_admissible hs)).trans (hC W))⟩

theorem transformLimit_ultralimit {f : Functional CoordSlot} (hf : NestedPowerBound PartitionPath.IsAdapted2 P.J f)
    {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → SystemTransform) : TransformLimit 𝒰 W f fun s => exists_ultrafilter_limit 𝒰 fun i =>
        f (s.mapPaths (W i).weightedCopies) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.exists_uniform_abs_bound hf hs
    tendsto_ultrafilterLimit_of_bounded 𝒰 (.of_forall fun i => hC (W i))
end LimitConstruction

end AuxiliaryTheory
