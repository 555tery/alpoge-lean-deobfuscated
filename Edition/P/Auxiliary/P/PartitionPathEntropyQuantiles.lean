/- Reading edition
Develops entropy quantiles of adapted partition paths and proves scaling, translation,
disjoint additivity, support invariance and the vanishing criterion for their
self-pairing.
-/

module

public import P.Auxiliary.A.AntitoneProfilesAndQuantileIntegrals
public import P.Auxiliary.P.PartitionPathSupportCalculus

@[expose] public section

open Set
noncomputable section
namespace AuxiliaryTheory.PartitionQuantiles
open PartitionPath
set_option linter.unusedSectionVars false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : PartitionPath N} {Y Y' : CoordIndex N}

def weight3 (I : Finset N) (x : PartitionPath N) (t : ℝ) : ℝ := partitionEntropy I (x.joinAt I t)

theorem quantile_eq_weight_quantile (x : PartitionPath N) (I : Finset N) : x.importedProjectiveLevelBound I =
    quantile (weight3 I x) := rfl

theorem antitone_of_adapted (h : x.Adapted2 I) : IsTailProfile (partitionEntropy I (agreeOn I)) (weight3 I x) where
  anti _ _ st := entropy_antitone I (join_at_monotone h st)
  left t := (h.left t).imp fun _ hAgree => ⟨hAgree.1, fun s hs => by rw [weight3, weight3, PartitionPath.joinAt,
      hAgree.2 s hs, PartitionPath.joinAt]⟩
  low := h.low.imp fun a ha t ht => by
    rw [weight3, PartitionPath.joinAt, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [weight3, PartitionPath.joinAt, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, entropy_top]

theorem entropy_integral_congr {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (partitionEntropy I (agreeOn I)), u r = v r) :
    ∫ r in (0 : ℝ)..partitionEntropy I (agreeOn I), u r = ∫ r in (0 : ℝ)..partitionEntropy I (agreeOn I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (entropy_nonneg2 _ _)] at hr))

section OrderedLevels
variable {r : ℝ}

theorem quantile_scale (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.scale_transfer_props ξ).importedProjectiveLevelBound I r = ξ * x.importedProjectiveLevelBound I r := by
  rw [PartitionPath.importedProjectiveLevelBound, PartitionPath.importedProjectiveLevelBound, ← smul_eq_mul,
      ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem quantile_lift (h : x.Adapted2 I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (partitionEntropy I (agreeOn I))) :
    (x.lift ϱ I).importedProjectiveLevelBound I r = ϱ + x.importedProjectiveLevelBound I r :=
  quantile_eq_of_superlevel_iff (e := weight3 I (x.lift ϱ I)) fun t => by
    rw [weight3, join_at_lift, ← sub_le_iff_le_add', quantile_eq_weight_quantile, (antitone_of_adapted h).le_quantile_iff hr, weight3]

theorem quantile_of_single_step {a : ℝ} (h : ∀ t, x.joinAt I t = if t ≤ a then agreeOn I else ⊤)
    (hr : r ∈ Ioc 0 (partitionEntropy I (agreeOn I))) : x.importedProjectiveLevelBound I r = a :=
  quantile_eq_of_superlevel_iff (e := weight3 I x) fun t => by
    rw [weight3, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [entropy_top]; exact hr.1.not_ge) ht

theorem quantile_partition_step (h : Y.On2 I) (hr : r ∈ Ioc 0 (partitionEntropy I (agreeOn I))) :
    (F Y).importedProjectiveLevelBound I r = if r ≤ partitionEntropy I Y then 1 else 0 :=
  quantile_eq_of_superlevel_iff (e := weight3 I (F Y)) fun t => by
    rw [weight3, join_at_partition_step h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [entropy_top]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [entropy_top]; exact hr.1.not_ge) ‹_›

theorem quantile_move {g : Equiv.Perm (Config N)} (hg : Renaming g I) : (x.move g).importedProjectiveLevelBound I =
    x.importedProjectiveLevelBound I := by
  funext r
  simp only [PartitionPath.importedProjectiveLevelBound, join_at_move hg, (hg.move_preserves_support_and_count (join_at_on x I _)).2]

end OrderedLevels

theorem quantile_inner_top_right (x : PartitionPath N) : quantileInner I x topPath = 0 := by
  rw [quantileInner, entropy_integral_congr (v := fun _ => 0) fun r hr => by rw [quantile_of_single_step join_at_top_path hr, mul_zero],
    intervalIntegral.integral_zero]

theorem quantile_inner_steps_of_le (h : Y.On2 I) (le : Y ≤ Y') : quantileInner I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.On2 I := h.trans le
  have val : ∀ r ∈ Ioc 0 (partitionEntropy I (agreeOn I)), (F Y).importedProjectiveLevelBound I r *
      (F Y').importedProjectiveLevelBound I r =
      indicator {r | r ≤ partitionEntropy I Y'} (fun _ => (1 : ℝ)) r := fun r hr => by
    rw [quantile_partition_step h hr, quantile_partition_step h' hr, indicator_apply]
    by_cases hr' : r ≤ partitionEntropy I Y'
    · simp [hr', hr'.trans (entropy_antitone I le)]
    · simp [hr']
  rw [quantileInner, entropy_integral_congr val, intervalIntegral.integral_indicator ⟨entropy_nonneg2 _ _, entropy_antitone I h'⟩]
  simp

theorem weight_add_of_disjoint (h : x.Adapted2 I) (h' : x'.Adapted2 I') (hd : Disjoint I I') (t : ℝ) :
    weight3 (I ∪ I') (x.add x') t = weight3 I x t + weight3 I' x' t := by
  rw [weight3, join_at_add_of_disjoint h h' hd, entropy_inf_of_disjoint_support hd (join_at_on _ _ _) (join_at_on _ _ _),
      weight3, weight3]

theorem quantile_inner_self_add_of_disjoint (h : x.Adapted2 I) (h' : x'.Adapted2 I') (hd : Disjoint I I') :
    quantileInner (I ∪ I') (x.add x') (x.add x') = quantileInner I x x + quantileInner I' x' x' :=
  (antitone_of_adapted h).integral_quantile_sq_add (antitone_of_adapted h') (antitone_of_adapted (h.add h' hd))
      (weight_add_of_disjoint h h' hd)

theorem join_at_le_of_comparable_union (h : x.Adapted2 I) (h' : x'.Adapted2 I) (hd : Disjoint I D) (hc : Comparable3 (I ∪ D) x x')
    (hD : partitionEntropy D (agreeOn D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.joinAt I s ≤ x'.joinAt I t := by
  have comp := hc.2.2 s t
  rw [join_at_union_of_disjoint h hd, join_at_union_of_disjoint h' hd, join_at_top_path, join_at_top_path,
      ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact le_of_inf_agree_on_le_of_disjoint (join_at_on _ _ _) (join_at_on _ _ _) hd le
  · have top : ⊤ ≤ agreeOn D := le_of_inf_agree_on_le_of_disjoint le_top le_rfl hd.symm
      (inf_le_right.trans ((join_at_on x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, entropy_top]) hD

theorem comparable_symm (h : Comparable3 I x x') : Comparable3 I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem quantile_inner_union_of_disjoint (h : x.Adapted2 I) (h' : x'.Adapted2 I) (hd : Disjoint I D) (hc : Comparable3 (I ∪ D) x x') :
    quantileInner (I ∪ D) x x' = quantileInner I x x' := by
  have hTopAdapted : (topPath : PartitionPath N).Adapted2 D := supported_zero
  have more : ∀ {y : PartitionPath N}, y.Adapted2 I → ∀ t, weight3 (I ∪ D) y t = weight3 I y t + weight3 D topPath t := fun hy t => by
    rw [← weight_add_of_disjoint hy hTopAdapted hd, add_zero2]
  have drop : ∀ t, weight3 D (topPath : PartitionPath N) t = if t ≤ 0 then partitionEntropy D (agreeOn D) else 0 := fun t => by
    rw [weight3, join_at_top_path, apply_ite (partitionEntropy D), entropy_top]
  rw [← add_zero (quantileInner I x x'), ← quantile_inner_top_right (I := D) topPath]
  refine (IsTailProfile.integral_quantile_mul_add_of_min_add (antitone_of_adapted h) (antitone_of_adapted h')
      (antitone_of_adapted hTopAdapted) (antitone_of_adapted hTopAdapted) (antitone_of_adapted hc.1)
    (antitone_of_adapted hc.2.1) fun s t => ?_ :)
  have pos := entropy_nonneg2 D (agreeOn D)
  rw [more h, more h', drop, drop]
  by_cases hD : partitionEntropy D (agreeOn D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le : weight3 I x' t ≤ weight3 I x s := entropy_antitone I (join_at_le_of_comparable_union h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le : weight3 I x s ≤ weight3 I x' t := entropy_antitone I (join_at_le_of_comparable_union h' h hd (comparable_symm hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]

theorem quantile_inner_eq_of_subset (h : x.Adapted2 I) (h' : x'.Adapted2 I) (le : I ⊆ I') (hc : Comparable3 I' x x') :
    quantileInner I' x x' = quantileInner I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact quantile_inner_union_of_disjoint h h' Finset.disjoint_sdiff hc

theorem comparable_self2 (h : x.Adapted2 I) : Comparable3 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => join_at_monotone h st) fun hts => join_at_monotone h hts⟩

theorem eq_top_path_of_quantile_inner_zero (h : x.Adapted2 I) (h₀ : quantileInner I x x = 0) : x = topPath := by
  obtain ⟨above, below⟩ := (antitone_of_adapted h).profile_of_integral_quantile_sq_zero h₀
  funext t
  rw [PartitionPathRenaming.top_path_apply]
  split_ifs with ht
  · rw [h.neg t ht, ← eq_of_le_of_entropy_le (Y := agreeOn I) le_rfl (join_at_on x I t) (below t ht).ge, agreeOn_inf_agreeOff]
  · rw [← join_at_of_pos h (not_le.1 ht)]
    exact eq_of_le_of_entropy_le (join_at_on x I t) le_top ((above t (not_le.1 ht)).trans (entropy_top I).symm).le

end AuxiliaryTheory.PartitionQuantiles
