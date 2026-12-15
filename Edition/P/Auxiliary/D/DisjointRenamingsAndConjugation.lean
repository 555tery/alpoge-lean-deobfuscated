/- Reading edition
Proves that disjointly supported renamings commute and constructs a conjugating
permutation that centralizes a prescribed subgroup while moving a renaming into a
restricted subgroup.
-/

module

public import P.Auxiliary.F.FiniteRenamingsAndCoordinateCopies

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace PairRenamingStabilizers

theorem renaming_apply_of_notMem {g : Equiv.Perm (Config CoordSlot)} {S : Finset CoordSlot} (hg : Renaming g S) (ω : Config CoordSlot)
    {n : CoordSlot} (hn : n ∉ S) : g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩

theorem renaming_agree_on_disjoint {g : Equiv.Perm (Config CoordSlot)} {S I : Finset CoordSlot} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : Config CoordSlot) : agreeOn I (g ω) ω :=
  funext fun n => renaming_apply_of_notMem hg ω (Finset.disjoint_right.1 hd n.2)

private theorem commute_apply_off_right {g h : Equiv.Perm (Config CoordSlot)} {S T : Finset CoordSlot} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : Config CoordSlot) {n : CoordSlot} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [renaming_apply_of_notMem hh _ hn]
  by_cases hS : n ∈ S
  · exact congrFun (hg.2 _ _ (renaming_agree_on_disjoint hh hd.symm ω)) ⟨n, hS⟩
  · rw [renaming_apply_of_notMem hg _ hS, renaming_apply_of_notMem hg _ hS, renaming_apply_of_notMem hh _ hn]

theorem disjoint_renamings_commute {g h : Equiv.Perm (Config CoordSlot)} {S T : Finset CoordSlot} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  ext1 ω
  funext n
  by_cases hn : n ∈ T
  · exact (commute_apply_off_right hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact commute_apply_off_right hg hh hd ω hn

theorem renaming_conj_of_move_agreement {s g : Equiv.Perm (Config CoordSlot)} {T T' : Finset CoordSlot} (hg : Renaming g T)
    (hAgreeOnMove : (agreeOn T).move s = agreeOn T') (hoff : (agreeOff T).move s = agreeOff T') : Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← hAgreeOnMove, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change agreeOff T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change agreeOn T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω

theorem agree_on_antitone {I J : Finset CoordSlot} (h : I ⊆ J) : agreeOn J ≤ agreeOn I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem stabilizer_mono {Z Z' : CoordIndex CoordSlot} (h : Z ≤ Z') : diagonal_equalizer_stable Z ≤
    diagonal_equalizer_stable Z' := fun _ hg ω => h (hg ω)

variable (I I' : Finset CoordSlot)

def restrictedStabilizer (S : Finset CoordSlot) : Subgroup (finiteRenamingGroup CoordSlot) :=
  diagonal_equalizer_stable (agreeOn (I ∩ I')) ⊓ (renamingSubgroup (S \ (I \ I'))).subgroupOf (finiteRenamingGroup CoordSlot)

variable {I I'}

theorem mem_restricted_stabilizer_iff {S : Finset CoordSlot} {g : finiteRenamingGroup CoordSlot} :
    g ∈ restrictedStabilizer I I' S ↔ g ∈ diagonal_equalizer_stable (agreeOn (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl

theorem restricted_stabilizer_mono : Monotone (restrictedStabilizer I I') := fun _ _ h _ hg =>
  mem_restricted_stabilizer_iff.2 ⟨hg.1, (mem_restricted_stabilizer_iff.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩

theorem restricted_stabilizer_le_stabilizer (S : Finset CoordSlot) : restrictedStabilizer I I' S ≤
    diagonal_equalizer_stable (agreeOn I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, hStabAux⟩ := mem_restricted_stabilizer_iff.1 hg
  by_cases hn : n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact renaming_apply_of_notMem hStabAux ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)

theorem exists_centralizing_conjugator (S : Finset CoordSlot) {g : finiteRenamingGroup CoordSlot} (hg :
    g ∈ diagonal_equalizer_stable (agreeOn (I ∩ I'))) :
    ∃ s : finiteRenamingGroup CoordSlot, s ∈ diagonal_equalizer_stable (agreeOn I') ∧ (∀ h ∈ restrictedStabilizer I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ restrictedStabilizer I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, hPermAux, hPermImage, supp⟩ := exists_disjoint_copy_involution (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, hLiftSpec⟩ := exists_renaming_of_index_perm σ (fun n => congrArg (· + 2) (size n)) _ supp
  have hDisjImage : ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    hPermImage.mono_right (hB.trans Finset.subset_union_left)
  have hLiftMem : (⟨s, _, hs⟩ : finiteRenamingGroup CoordSlot) ∈ diagonal_equalizer_stable (agreeOn I') :=
      renaming_agree_on_disjoint hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      hDisjImage (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, hLiftMem, fun h hh => Subtype.ext ?_, T.image σ, mem_restricted_stabilizer_iff.2 ⟨?_, ?_⟩⟩
  · refine disjoint_renamings_commute hs (mem_restricted_stabilizer_iff.1 hh).2 (Finset.disjoint_union_left.2
      ⟨Finset.disjoint_sdiff, hDisjImage ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have hInterAux := stabilizer_mono (agree_on_antitone (Finset.inter_subset_right (s₁ := I))) hLiftMem
    exact mul_mem (mul_mem hInterAux hg) (inv_mem hInterAux)
  · have hDisjT : Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn hNMemDiff => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back : σ (σ t) = t := congrArg (fun τ : Equiv.Perm CoordSlot => τ t) hPermAux
      exact Finset.disjoint_left.1 (hDisjImage Finset.subset_union_right) (Finset.mem_image.2 ⟨_, hNMemDiff, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint hDisjT]
    exact renaming_conj_of_move_agreement hT (hLiftSpec T).1 (hLiftSpec T).2

end PairRenamingStabilizers
end AuxiliaryTheory
