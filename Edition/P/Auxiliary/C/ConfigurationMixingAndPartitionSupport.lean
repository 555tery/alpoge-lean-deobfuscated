/- Reading edition
Uses coordinate mixing to establish intersection and union rules for partition supports,
reconstruct restricted relations, and transport renamings by conjugation.
-/

module

public import P.Auxiliary.F.FiniteRenamingsAndCoordinateCopies
public import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PartitionPathTheory
open PartitionPathRenaming
set_option linter.unusedSectionVars false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : CoordIndex N}

def mixRows (I : Finset N) (a b : Config N) : Config N := fun n => if n ∈ I then b n else a n

theorem agree_on_mix_rows (a b : Config N) : agreeOn I (mixRows I a b) b := agree_on_iff.2 fun _ hn => ite_eq_left hn
theorem agree_off_mix_rows (a b : Config N) : agreeOff I a (mixRows I a b) := agree_off_iff.2 fun _ hn => (ite_eq_right hn).symm

theorem mix_rows_eq_of_agree_off {a b : Config N} (h : agreeOff I a b) : mixRows I a b = b := by
  funext n
  by_cases hn : n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (agree_off_iff.1 h n hn)]

theorem mix_rows_congr_of_agree_on (c : Config N) {a b : Config N} (h : agreeOn I a b) : mixRows I c a = mixRows I c b := by
  funext n
  by_cases hn : n ∈ I
  · simp only [mixRows, hn, ite_true, agree_on_iff.1 h n hn]
  · simp only [mixRows, hn, ite_false]

theorem mix_rows_mix_rows_eq_inter (c a : Config N) : mixRows I' c (mixRows I c a) = mixRows (I ∩ I') c a := by
  funext n
  by_cases hn : n ∈ I <;> by_cases hn' : n ∈ I' <;> simp [mixRows, hn, hn']

theorem agree_off_le_agree_on_of_disjoint (hd : Disjoint I I') : agreeOff I ≤ agreeOn I' :=
  fun _ _ e => agree_on_iff.2 fun n hn => agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem agreeOn_inf_agreeOff : agreeOn I ⊓ agreeOff I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [agree_on_iff.1 e.1 n hn, agree_off_iff.1 e.2 n hn]

theorem inf_agree_off_eq_bot_of_le (h : Y ≤ agreeOn I) : Y ⊓ agreeOff I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans agreeOn_inf_agreeOff.le)

theorem on_mono (h : Y.On2 I) (le : I ⊆ I') : Y.On2 I' := (agree_on_antitone le).trans h

theorem inf_on_union (h : Y.On2 I) (h' : Y'.On2 I') : (Y ⊓ Y').On2 (I ∪ I') :=
  le_inf (on_mono h Finset.subset_union_left) (on_mono h' Finset.subset_union_right)

theorem on_inter (h : Y.On2 I) (h' : Y.On2 I') : Y.On2 (I ∩ I') := fun a b e =>
  Y.trans (h' (agree_on_iff.2 fun n hn => by
    by_cases hI : n ∈ I
    · rw [mixRows, ite_eq_left hI, agree_on_iff.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [mixRows, ite_eq_right hI])) (h (agree_on_mix_rows a b))

theorem inf_agree_off_sup_agree_on (h : Y.On2 I) : Y ⊓ agreeOff I ⊔ agreeOn I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ agreeOff I) a (mixRows I a b) := ⟨Y.trans e (Y.symm (h (agree_on_mix_rows a b))), agree_off_mix_rows a b⟩
  exact (Y ⊓ agreeOff I ⊔ agreeOn I).trans (le_sup_left (a := Y ⊓ agreeOff I) h₁) (le_sup_right (b := agreeOn I) (agree_on_mix_rows a b))

theorem sup_restrictions_of_disjoint (h : Y.On2 I) (h' : Y'.On2 I') (hd : Disjoint I I') :
    Y ⊓ agreeOff I ⊔ Y' ⊓ agreeOff I' = Y ⊓ Y' ⊓ agreeOff (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((agree_off_le_agree_on_of_disjoint hd).trans h')
  · exact inf_le_right.trans (agree_off_mono Finset.subset_union_left)
  · exact inf_le_right.trans ((agree_off_le_agree_on_of_disjoint hd.symm).trans h)
  · exact inf_le_right.trans (agree_off_mono Finset.subset_union_right)
  have h₁ : (Y ⊓ agreeOff I) a (mixRows I a b) := ⟨Y.trans e.1.1 (Y.symm (h (agree_on_mix_rows a b))), agree_off_mix_rows a b⟩
  have h₂ : (Y' ⊓ agreeOff I') (mixRows I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (agree_off_le_agree_on_of_disjoint hd (agree_off_mix_rows a b)))) e.1.2, agree_off_iff.2 fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (agree_off_iff.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ agreeOff I') h₁) (le_sup_right (a := Y ⊓ agreeOff I) h₂)

def StableUnderMixRows (I : Finset N) (Z : CoordIndex N) : Prop := ∀ c a b, Z a b → Z (mixRows I c a) (mixRows I c b)

theorem independent_inf_agree_off (h : Y.On2 I) : StableUnderMixRows I (Y ⊓ agreeOff I) := fun c a b e =>
  ⟨Y.trans (h (agree_on_mix_rows c a)) (Y.trans e.1 (Y.symm (h (agree_on_mix_rows c b)))),
    (agreeOff I).trans ((agreeOff I).symm (agree_off_mix_rows c a)) (agree_off_mix_rows c b)⟩

theorem StableUnderMixRows.inter2 (h : StableUnderMixRows I Z) (h' : StableUnderMixRows I' Z) :
    StableUnderMixRows (I ∩ I') Z := fun c a b e => by
  simpa only [mix_rows_mix_rows_eq_inter] using h' c _ _ (h c a b e)

theorem StableUnderMixRows.eq_sup_agree_on_inf_agree_off (h : StableUnderMixRows I Z) (le : Z ≤ agreeOff I) : Z =
    (Z ⊔ agreeOn I) ⊓ agreeOff I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle : Z ⊔ agreeOn I ≤ Setoid.comap (mixRows I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (mixRows I a u) (mixRows I a v)
      rw [mix_rows_congr_of_agree_on a huv]
  have := hle e.1
  change Z (mixRows I a a) (mixRows I a b) at this
  rwa [mix_rows_eq_of_agree_off ((agreeOff I).refl' a), mix_rows_eq_of_agree_off e.2] at this

theorem le_agree_off_inter (h : Z ≤ agreeOff I) (h' : Z ≤ agreeOff I') : Z ≤ agreeOff (I ∩ I') := fun a b e =>
  agree_off_iff.2 fun n hn => by
    by_cases hI : n ∈ I
    exacts [agree_off_iff.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), agree_off_iff.1 (h e) n hI]

theorem move_bot (g : Equiv.Perm (Config N)) : (⊥ : CoordIndex N).move g = ⊥ := (moveOrderIso g).map_bot
theorem move_top (g : Equiv.Perm (Config N)) : (⊤ : CoordIndex N).move g = ⊤ := (moveOrderIso g).map_top

theorem move_agree_off_of_disjoint {g : Equiv.Perm (Config N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (agreeOff I').move g = agreeOff I' := by
  have split : agreeOff I' = agreeOn I ⊓ agreeOff (I ∪ I') := by
    refine le_antisymm (le_inf (agree_off_le_agree_on_of_disjoint hd.symm) (agree_off_mono Finset.subset_union_right)) fun a b e => ?_
    refine agree_off_iff.2 fun n hn => ?_
    by_cases hI : n ∈ I
    exacts [agree_on_iff.1 e.1 n hI, agree_off_iff.1 e.2 n (by simp [hI, hn])]
  rw [split, CoordIndex.move_inf, hg.move_coordinate_relations.1, (hg.mono Finset.subset_union_left).move_coordinate_relations.2]

theorem renaming_conj_of_move_agreement {g r : Equiv.Perm (Config N)} (hg : Renaming g I) (h₁ : (agreeOn I).move r = agreeOn I')
    (h₂ : (agreeOff I).move r = agreeOff I') : Renaming (r * g * r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [move_iff, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [move_iff, Equiv.Perm.inv_def] using hg.2 _ _ (move_iff.1 e)

end AuxiliaryTheory.PartitionPathTheory
