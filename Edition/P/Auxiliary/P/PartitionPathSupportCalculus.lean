/- Reading edition
Uses coordinate mixing to establish partition order identities and computes supported
joins of lifted, renamed and added paths and several elementary step paths.
-/

module

public import P.Auxiliary.S.SupportedChainsAndWeightedCopies
public import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PartitionQuantiles
open PartitionPathRenaming PartitionPath
set_option linter.unusedSectionVars false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' D : Finset N} {x x' : PartitionPath N} {Y Y' Z : CoordIndex N}

private def splice (I : Finset N) (a b : Config N) : Config N := fun n => if n ∈ I then b n else a n

private theorem agreeOn_splice (a b : Config N) : agreeOn I (splice I a b) b := agree_on_iff.2 fun _ hn => ite_eq_left hn
private theorem agreeOff_splice (a b : Config N) : agreeOff I a (splice I a b) := agree_off_iff.2 fun _ hn => (ite_eq_right hn).symm

theorem agree_off_le_agree_on_of_disjoint (hd : Disjoint I D) : agreeOff I ≤ agreeOn D :=
  fun _ _ e => agree_on_iff.2 fun n hn => agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem agreeOn_inf_agreeOff : agreeOn I ⊓ agreeOff I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [agree_on_iff.1 e.1 n hn, agree_off_iff.1 e.2 n hn]

theorem inf_agree_off_sup_agree_on (h : Y.On2 I) : Y ⊓ agreeOff I ⊔ agreeOn I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ agreeOff I) a (splice I a b) := ⟨Y.trans e (Y.symm (h (agreeOn_splice a b))), agreeOff_splice a b⟩
  exact (Y ⊓ agreeOff I ⊔ agreeOn I).trans (le_sup_left (a := Y ⊓ agreeOff I) h₁) (le_sup_right (b := agreeOn I) (agreeOn_splice a b))

theorem le_of_inf_agree_on_le_of_disjoint (hY : Y.On2 I) (hDataZ : Z.On2 I) (hd : Disjoint I D) (h : Y ⊓ agreeOn D ≤ Z) : Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (agreeOn_splice a b))), agree_off_le_agree_on_of_disjoint hd
      (agreeOff_splice a b)⟩) (hDataZ (agreeOn_splice a b))

theorem join_at_on (x : PartitionPath N) (I : Finset N) (t : ℝ) : (x.joinAt I t).On2 I := le_sup_right

theorem join_at_monotone (h : x.Adapted2 I) : Monotone (x.joinAt I) := fun _ _ st => sup_le_sup_right (h.mono st) _

theorem join_at_of_pos (h : x.Adapted2 I) {t : ℝ} (ht : 0 < t) : x.joinAt I t = x t := sup_eq_left.2 (h.pos t ht)

theorem join_at_lift (ϱ t : ℝ) : (x.lift ϱ I).joinAt I t = x.joinAt I (t - ϱ) := by
  rw [PartitionPath.joinAt, PartitionPath.lift]
  split_ifs
  exacts [inf_agree_off_sup_agree_on (join_at_on x I _), sup_eq_left.2 (join_at_on x I _)]

theorem join_at_partition_step (h : Y.On2 I) (t : ℝ) : (F Y).joinAt I t = if t ≤ 0 then agreeOn I else if t ≤ 1 then Y else ⊤ := by
  rw [PartitionPath.joinAt, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]

theorem join_at_top_path (t : ℝ) : (topPath : PartitionPath N).joinAt I t = if t ≤ 0 then agreeOn I else ⊤ := by
  rw [topPath, join_at_partition_step le_top, ite_self]

theorem join_at_agree_on_step (t : ℝ) : (F (agreeOn I)).joinAt I t = if t ≤ 1 then agreeOn I else ⊤ := by
  rw [join_at_partition_step le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]

theorem join_at_neg_step_top (t : ℝ) : (negStep ⊤ I).joinAt I t = if t ≤ -1 then agreeOn I else ⊤ := by
  rw [PartitionPath.joinAt, negStep]
  split_ifs
  exacts [bot_sup_eq _, inf_agree_off_sup_agree_on le_top, top_sup_eq _]

theorem join_at_move {g : Equiv.Perm (Config N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).joinAt I t = (x.joinAt I t).move g := by
  rw [PartitionPath.joinAt, PartitionPath.joinAt, CoordIndex.move_sup, hg.move_coordinate_relations.1]
  rfl

theorem join_at_add_of_disjoint (h : x.Adapted2 I) (h' : x'.Adapted2 I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').joinAt (I ∪ I') t = x.joinAt I t ⊓ x'.joinAt I' t := by
  have le : agreeOn (I ∪ I') ≤ x.joinAt I t ⊓ x'.joinAt I' t :=
    le_inf ((agree_on_antitone Finset.subset_union_left).trans (join_at_on x I t))
      ((agree_on_antitone Finset.subset_union_right).trans (join_at_on x' I' t))
  rw [PartitionPath.joinAt, PartitionPath.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((agree_off_le_agree_on_of_disjoint hd).trans (join_at_on x' I' t))
    · exact inf_le_right.trans ((agree_off_le_agree_on_of_disjoint hd.symm).trans (join_at_on x I t))
    ·
      have h₁ : (x.joinAt I t ⊓ agreeOff I) a (splice I a b) :=
        ⟨(x.joinAt I t).trans e.1 ((x.joinAt I t).symm (join_at_on x I t (agreeOn_splice a b))), agreeOff_splice a b⟩
      have h₂ : (x'.joinAt I' t ⊓ agreeOff I') (splice I a b) (splice I' (splice I a b) b) :=
        ⟨(x'.joinAt I' t).trans ((x'.joinAt I' t).symm (join_at_on x' I' t (agree_off_le_agree_on_of_disjoint hd (agreeOff_splice a b))))
          ((x'.joinAt I' t).trans e.2 ((x'.joinAt I' t).symm (join_at_on x' I' t (agreeOn_splice _ b)))), agreeOff_splice _ b⟩
      have h₃ : agreeOn (I ∪ I') (splice I' (splice I a b) b) b := agree_on_iff.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [splice, hn]
      exact Setoid.trans' _ (le_sup_left (b := agreeOn (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.joinAt I' t ⊓ agreeOff I') h₁) (le_sup_right (a := x.joinAt I t ⊓ agreeOff I) h₂)))
        (le_sup_right (b := agreeOn (I ∪ I')) h₃)
  · rw [← join_at_of_pos h (not_le.1 ht), ← join_at_of_pos h' (not_le.1 ht), sup_eq_left.2 le]

theorem join_at_union_of_disjoint (h : x.Adapted2 I) (hd : Disjoint I D) (t : ℝ) :
    x.joinAt (I ∪ D) t = x.joinAt I t ⊓ (topPath : PartitionPath N).joinAt D t := by
  rw [← join_at_add_of_disjoint h PartitionPath.supported_zero hd, add_zero2]

theorem comparable_with_agree_on_or_top (hY : Y.On2 I) (p : Prop) [Decidable p] :
    Y ≤ (if p then agreeOn I else ⊤) ∨ (if p then agreeOn I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]

end AuxiliaryTheory.PartitionQuantiles
