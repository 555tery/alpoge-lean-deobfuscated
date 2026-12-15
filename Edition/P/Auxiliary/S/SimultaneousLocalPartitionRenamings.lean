/- Reading edition
Constructs local renamings matching compatible permutations on adapted partition paths and
aligns two families of copies with pairwise disjoint target sets.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportH

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PartitionCopies

private theorem agreeOn_iff {I : Finset CoordSlot} {ω ω' : Config CoordSlot} : agreeOn I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

private theorem agreeOff_iff {I : Finset CoordSlot} {ω ω' : Config CoordSlot} : agreeOff I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

structure AffineCompatible (g : Equiv.Perm (Config CoordSlot)) (I B : Finset CoordSlot) : Prop where
  exists_uniform_gram_eq : (agreeOn I).move g = agreeOn B
  hMove4 : (agreeOff I).move g = agreeOff B

namespace AffineCompatible
variable {g g' : Equiv.Perm (Config CoordSlot)} {I B B' : Finset CoordSlot}

theorem mul (h' : AffineCompatible g' B B') (h : AffineCompatible g I B) : AffineCompatible (g' * g) I B' :=
  ⟨by rw [CoordIndex.move_mul, h.exists_uniform_gram_eq, h'.exists_uniform_gram_eq], by rw [CoordIndex.move_mul, h.hMove4, h'.hMove4]⟩

theorem inv2 (h : AffineCompatible g I B) : AffineCompatible g⁻¹ B I :=
  ⟨by rw [← h.exists_uniform_gram_eq, ← CoordIndex.move_mul, inv_mul_cancel, CoordIndex.move_one],
    by rw [← h.hMove4, ← CoordIndex.move_mul, inv_mul_cancel, CoordIndex.move_one]⟩

theorem adapted_path_of_steps (h : AffineCompatible g I B) {x : PartitionPath CoordSlot} (hx : x.Adapted2 I) :
    (x.move g).Adapted2 B := hx.move h.exists_uniform_gram_eq h.hMove4

theorem agreeOn_iff_of_compatible (h : AffineCompatible g I B) {ω ω' : Config CoordSlot} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← agreeOn_iff, ← agreeOn_iff, ← h.exists_uniform_gram_eq]
  change agreeOn I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end AffineCompatible

section Swap
variable {u : Equiv.Perm (Config CoordSlot)} {B B' : Finset CoordSlot}

private def swapConfig (u : Equiv.Perm (Config CoordSlot)) (B B' : Finset CoordSlot) (ω : Config CoordSlot) : Config CoordSlot :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem swap_with_image_apply_target {n : CoordSlot} (hn : n ∈ B') (ω : Config CoordSlot) : swapConfig u B B' ω n = u ω n :=
  ite_eq_left hn

private theorem swap_with_image_apply_source (hd : Disjoint B B') {n : CoordSlot} (hn : n ∈ B) (ω : Config CoordSlot) :
    swapConfig u B B' ω n = u⁻¹ ω n := by
  rw [swapConfig, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]

private theorem swap_with_image_apply_outside {n : CoordSlot} (hn : n ∉ B) (hn' : n ∉ B') (ω : Config CoordSlot) :
    swapConfig u B B' ω n = ω n := by
  rw [swapConfig, ite_eq_right hn', ite_eq_right hn]

private theorem swapConfig_involutive (hu : AffineCompatible u B B') (hd : Disjoint B B') :
    Function.Involutive (swapConfig u B B') := fun ω => funext fun n => by
  by_cases hn' : n ∈ B'
  · rw [swap_with_image_apply_target hn', hu.agreeOn_iff_of_compatible.2 (fun m hm => swap_with_image_apply_source hd hm ω) n hn']
    simp
  by_cases hn : n ∈ B
  · rw [swap_with_image_apply_source hd hn, hu.inv2.agreeOn_iff_of_compatible.2 (fun m hm => swap_with_image_apply_target hm ω) n hn]
    simp
  · rw [swap_with_image_apply_outside hn hn', swap_with_image_apply_outside hn hn']

theorem AffineCompatible.exists_renaming_of_perm (hu : AffineCompatible u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : PartitionPath CoordSlot, x.Adapted2 B → x.move h = x.move u := by
  have inv := swapConfig_involutive hu hd
  have on : ∀ Y : CoordIndex CoordSlot, Y.On2 B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have hYInv : ∀ ω, Y (swapConfig u B B' ω) (u⁻¹ ω) := fun ω => hY (agreeOn_iff.2 fun n hn => swap_with_image_apply_source hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (hYInv ω)) (Y.trans' e (hYInv ω')),
      fun e => Y.trans' (hYInv ω) (Y.trans' e (Y.symm' (hYInv ω')))⟩
  have away : (agreeOff B).move inv.toPerm = agreeOff B' := by
    ext ω ω'
    change agreeOff B (swapConfig u B B' ω) (swapConfig u B B' ω') ↔ _
    rw [agreeOff_iff, agreeOff_iff]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn : n ∈ B
      · refine hu.agreeOn_iff_of_compatible.1 (fun m hm => ?_) n hn
        simpa only [swap_with_image_apply_target hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [swap_with_image_apply_outside hn hn'] using e n hn
    · by_cases hn' : n ∈ B'
      · rw [swap_with_image_apply_target hn', swap_with_image_apply_target hn']
        exact hu.agreeOn_iff_of_compatible.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [swap_with_image_apply_outside hn hn', swap_with_image_apply_outside hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => agreeOff_iff.2 fun n hn => ?_, fun ω ω' e => agreeOn_iff.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact swap_with_image_apply_outside hn.1 hn.2 ω
  · rw [agreeOn_iff] at e
    change swapConfig u B B' ω n = swapConfig u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [swap_with_image_apply_source hd hn, swap_with_image_apply_source hd hn]
      exact hu.inv2.agreeOn_iff_of_compatible.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [swap_with_image_apply_target hn, swap_with_image_apply_target hn]
      exact hu.agreeOn_iff_of_compatible.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [PartitionPath.move, PartitionPath.move, hx.neg t ht, CoordIndex.move_inf, CoordIndex.move_inf, away, hu.hMove4,
        on (x.joinAt B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (Config CoordSlot)} {B B' : A → Finset CoordSlot}

private theorem exists_renaming_disjoint_unions (hu : ∀ a ∈ s, AffineCompatible (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : PartitionPath CoordSlot, x.Adapted2 (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one2 _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, reindex2, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, hRenameInit, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).exists_renaming_of_perm (hd a (Finset.mem_insert_self _ _))
    have pairwise_first_rows_independent : ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀ * h, (hRenameInit.mono Finset.subset_union_left).mul (reindex2.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [PartitionPath.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.move_eq_of_disjoint_support reindex2, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc =>
          (pairwise_first_rows_independent c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).adapted_path_of_steps hx).move_eq_of_disjoint_support hRenameInit
          ((pairwise_first_rows_independent b hb').mono_right Finset.subset_union_right)

theorem exists_simultaneous_local_renaming (hu : ∀ a ∈ s, AffineCompatible (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, IsLocalRenaming h ∧ ∀ a ∈ s, ∀ x : PartitionPath CoordSlot, x.Adapted2 (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, hSigmaMap, fix⟩ := exists_disjoint_copy_involution (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, reindex2, -, carry⟩ := exists_renaming_of_index_perm σ (fun n => congrArg (· + 2) (size n)) _ fix
  have pairwise_first_rows_independent : ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    hSigmaMap.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, hRenameScaled, e⟩ := exists_renaming_disjoint_unions (u := fun a => τ * u a) (B' := fun a => (B' a).image σ)
    (fun a ha => AffineCompatible.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => pairwise_first_rows_independent a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, pairwise_first_rows_independent a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(pairwise_first_rows_independent b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹ * h, IsLocalRenaming.mul ⟨_, reindex2.inv2⟩ ⟨_, hRenameScaled⟩, fun a ha x hx => ?_⟩
  rw [PartitionPath.move_mul, e a ha x hx, ← PartitionPath.move_mul, inv_mul_cancel_left]

def IsLocalCopy (φ : PartitionPath CoordSlot → PartitionPath CoordSlot) (I B : Finset CoordSlot) : Prop :=
  ∃ g, IsLocalRenaming g ∧ AffineCompatible g I B ∧ ∀ x : PartitionPath CoordSlot, x.Adapted2 I → φ x = x.move g

namespace IsLocalCopy
variable {φ φ' : PartitionPath CoordSlot → PartitionPath CoordSlot} {I B B' : Finset CoordSlot} {x : PartitionPath CoordSlot}

theorem adapted_path_of_steps (h : IsLocalCopy φ I B) (hx : x.Adapted2 I) : (φ x).Adapted2 B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.adapted_path_of_steps hx

theorem norm (h : IsLocalCopy φ I B) (hx : x.Adapted2 I) : (φ x).norm = x.norm :=
  let ⟨_, reindex2, _, e⟩ := h
  e x hx ▸ PartitionPath.IsAdapted2.norm_move ⟨I, hx⟩ reindex2

theorem comp (h' : IsLocalCopy φ' B B') (h : IsLocalCopy φ I B) : IsLocalCopy (fun x => φ' (φ x)) I B' :=
  let ⟨g, reindex2, carry, e⟩ := h
  let ⟨g', hReindex6, hPointSpec, e'⟩ := h'
  ⟨g' * g, hReindex6.mul reindex2, hPointSpec.mul carry, fun x hx => by
    rw [PartitionPath.move_mul, ← e x hx, ← e' _ (h.adapted_path_of_steps hx)]⟩
end IsLocalCopy

theorem copy_filtration (c : ℕ) (I : Finset CoordSlot) : IsLocalCopy (PartitionPath.copyFiltration c) I (I.image
    (CoordSlot.copyIndex c)) :=
  let ⟨g, agreeOn, off, e⟩ := exists_renaming_realizing_copy c I
  ⟨g.1, g.2, ⟨agreeOn, off⟩, e⟩

theorem disjoint_copy_move {m : ℕ} (c : DisjointCopySystem m) (j : Fin m) (k : Fin (c.q j)) :
    IsLocalCopy (PartitionPath.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.exists_uniform_gram_eq j k, c.hMove4 j k⟩, fun _ _ => rfl⟩

theorem exists_renaming_between_copy_families {I : A → Finset CoordSlot} {φ φ' : A → PartitionPath CoordSlot → PartitionPath CoordSlot}
    (h : ∀ a ∈ s, IsLocalCopy (φ a) (I a) (B a)) (h' : ∀ a ∈ s, IsLocalCopy (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, IsLocalRenaming g ∧ ∀ a ∈ s, ∀ x : PartitionPath CoordSlot, x.Adapted2 (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ hPointSpec e' using h'
  obtain ⟨r, reindex2, hr⟩ := exists_simultaneous_local_renaming (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (hPointSpec a ha).mul (carry a ha).inv2) hB hB'
  refine ⟨r, reindex2, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).adapted_path_of_steps hx), ← PartitionPath.move_mul, inv_mul_cancel_right, e' a ha x hx]

end AuxiliaryTheory.PartitionCopies
