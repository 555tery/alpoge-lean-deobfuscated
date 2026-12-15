/- Reading edition
Shows that admissible partition paths are preserved by scaling, addition and renaming, and
establishes nonnegativity of partition entropy and quantile self-pairings.
-/

module

public import P.Auxiliary.A.AdaptedPathRealizations
public import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FiltrationRealization
variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex}

theorem renaming_symm {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, agreeOff I (g.symm ω) ω := fun ω => (agreeOff I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : Config BinaryIndex := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : agreeOn I η (g.symm ω') := PartitionPathRenaming.agree_on_iff.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · rw [PartitionPathRenaming.agree_on_iff.1 (hg.2 _ _ hη) n hn, g.apply_symm_apply]
      exact (PartitionPathRenaming.agree_on_iff.1 e n hn).symm
    · rw [PartitionPathRenaming.agree_off_iff.1 (hg.1 η) n hn, ← PartitionPathRenaming.agree_off_iff.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

theorem agreeOn_inf_agreeOff_eq_bot (I : Finset BinaryIndex) : agreeOn I ⊓ agreeOff I = ⊥ := by
  refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [PartitionPathRenaming.agree_on_iff.1 e.1 n hn, PartitionPathRenaming.agree_off_iff.1 e.2 n hn]

theorem admissible_of_step_conditions (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → CoordIndex.On2 (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : IsAdmissible I x := by
  have on : x.Adapted2 I :=
    { mono, finite, high, pos
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        · exact left t ht
      low := ⟨0, neg 0 le_rfl⟩
      neg := fun t ht => by rw [PartitionPath.joinAt, neg t ht, bot_sup_eq, agreeOn_inf_agreeOff_eq_bot] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

theorem admissible_mono (h : IsAdmissible I x) (hI : I ⊆ I') : IsAdmissible I' x := ⟨h.1, PartitionPathRenaming.adapted_mono h.2 hI⟩

theorem adapted_chain_top_path (I : Finset BinaryIndex) : IsAdmissible I PartitionPath.topPath :=
  admissible_mono ⟨⟨⟨∅, PartitionPathRenaming.supported_zero⟩, fun t ht => by rw [PartitionPathRenaming.top_path_apply,
      ite_eq_left ht]⟩, PartitionPathRenaming.supported_zero⟩
    (Finset.empty_subset I)

theorem admissible_scale_of_pos (h : IsAdmissible I x) {y : ℝ} (hy : 0 < y) : IsAdmissible I (x.scale_transfer_props y) := by
  refine admissible_of_step_conditions (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy)) fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le)
  · obtain ⟨ε, hε, eq⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => eq _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [lt_div_iff₀ hy, sub_mul, div_mul_cancel₀ t hy.ne']
    exact hs.1
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by rw [PartitionPath.scale_transfer_props, mul_div_cancel_right₀ t hy.ne', ht]⟩

theorem scaled_path_zero (x : PartitionPath BinaryIndex) : shift3 x 0 = PartitionPath.topPath := ite_eq_left le_rfl

theorem admissible_shift (h : IsAdmissible I x) (y : ℝ) : IsAdmissible I (shift3 x y) := by
  unfold shift3
  split_ifs with hy
  exacts [adapted_chain_top_path I, admissible_scale_of_pos h (not_le.1 hy)]

theorem importedChain_shift (h : x.ImportedChain) (y : ℝ) : (shift3 x y).ImportedChain :=
  let ⟨_, on⟩ := h.1
  (admissible_shift ⟨h, on⟩ y).1

private theorem admissible_add_same_support (h : IsAdmissible I x) (h' : IsAdmissible I x') : IsAdmissible I (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [PartitionPath.add, ht, h.1.2 t ht, h'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  refine admissible_of_step_conditions (fun s t hst => ?_) (((h.2.finite.image2 (· ⊓ ·) h'.2.finite).insert ⊥).subset ?_) (fun t ht => ?_)
    ?_ (fun t ht => (le_inf (h.2.pos t ht) (h'.2.pos t ht)).trans (pos t ht).ge) neg
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]
      exact bot_le
    · rw [pos s hs, pos t (hs.trans_le hst)]
      exact inf_le_inf (h.2.mono hst) (h'.2.mono hst)
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (neg t ht)
    · exact .inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩
  · obtain ⟨a, ha, eq⟩ := h.2.left t
    obtain ⟨b, hb, eq'⟩ := h'.2.left t
    refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
    have hSubLtMin := hs.1
    simp only [sub_lt_comm, lt_min_iff] at hSubLtMin
    rw [pos s (by linarith [hSubLtMin.1]), pos t ht, eq s ⟨by linarith [hSubLtMin.2.1], hs.2⟩,
      eq' s ⟨by linarith [hSubLtMin.2.2], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    refine ⟨max 1 (max a b), ?_⟩
    rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
    exact ⟨top_le_iff.1 (ha ▸ h.2.mono ((le_max_left a b).trans (le_max_right ..))),
      top_le_iff.1 (hb ▸ h'.2.mono ((le_max_right a b).trans (le_max_right ..)))⟩

theorem admissible_add_union (h : IsAdmissible I x) (h' : IsAdmissible I' x') : IsAdmissible (I ∪ I') (x.add x') :=
  admissible_add_same_support (admissible_mono h Finset.subset_union_left) (admissible_mono h' Finset.subset_union_right)

theorem admissible_move (h : IsAdmissible I x) {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) : IsAdmissible I (x.move g) := by
  have on := PartitionPathRenaming.adapted_move h.2 hg (renaming_symm hg)
  refine ⟨⟨⟨I, on⟩, fun t ht => ?_⟩, on⟩
  rw [PartitionPath.move, h.1.2 t ht]
  exact (PartitionPathRenaming.moveOrderIso g).map_bot

theorem add_topPath_and_topPath_add (x : PartitionPath BinaryIndex) : x.add PartitionPath.topPath = x ∧
    PartitionPath.topPath.add x = x := by
  constructor <;> funext t <;> rw [PartitionPath.add, PartitionPathRenaming.top_path_apply] <;> split_ifs <;> simp

theorem move_top_path (g : Equiv.Perm (Config BinaryIndex)) : (PartitionPath.topPath : PartitionPath BinaryIndex).move g =
    PartitionPath.topPath := by
  funext t
  rw [PartitionPath.move, PartitionPathRenaming.top_path_apply]
  split_ifs
  exacts [(PartitionPathRenaming.moveOrderIso g).map_bot, (PartitionPathRenaming.moveOrderIso g).map_top]

theorem shift_move (x : PartitionPath BinaryIndex) (g : Equiv.Perm (Config BinaryIndex)) (y : ℝ) : shift3 (x.move g) y =
    (shift3 x y).move g := by
  unfold shift3
  split_ifs
  exacts [(move_top_path g).symm, rfl]

theorem shift_add2 (x x' : PartitionPath BinaryIndex) (y : ℝ) : shift3 (x.add x') y = (shift3 x y).add (shift3 x' y) := by
  unfold shift3
  split_ifs with hy
  · exact (add_topPath_and_topPath_add _).1.symm
  · funext t
    simp only [PartitionPath.add, PartitionPath.scale_transfer_props, div_le_iff₀ (not_le.1 hy), zero_mul]

theorem compatible_self (h : x.Adapted2 I) : PartitionPath.Comparable3 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun l => sup_le_sup_right (h.mono l) _) fun l => sup_le_sup_right (h.mono l) _⟩

theorem partition_entropy_nonneg2 (I : Finset BinaryIndex) (Y : CoordIndex BinaryIndex) : 0 ≤ partitionEntropy I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (mod_cast Finset.dens_le_one))

theorem quantile_inner_self_nonneg (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : 0 ≤ PartitionPath.quantileInner I x x :=
  intervalIntegral.integral_nonneg (partition_entropy_nonneg2 I _) fun _ _ => mul_self_nonneg _

end AuxiliaryTheory.PlanarValuation.FiltrationRealization
