/- Reading edition
Uses entropy additivity to construct a finite renaming that fixes one partition and moves
the other onto a disjoint set of coordinates.
-/

module

public import P.Auxiliary.S.SupportedChainsAndWeightedCopies
import P.Auxiliary.E.EntropyEqualityAndIndependence
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PartitionRenaming

theorem exists_disjoint_support_renaming (I : Finset CoordSlot) : ∃ (I' : Finset CoordSlot) (g :
    finiteRenamingGroup CoordSlot), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (agreeOn I).move g.1 = agreeOn I' ∧ (agreeOff I).move g.1 = agreeOff I' := by
  obtain ⟨σ, size, -, hSigmaAux, fix⟩ := exists_disjoint_copy_involution I ∅
  obtain ⟨g, hg, -, move⟩ := exists_renaming_of_index_perm σ (fun n => congrArg (· + 2) (size n)) _ fix
  exact ⟨_, ⟨g, _, hg⟩, hSigmaAux.symm.mono_left Finset.subset_union_right, hg, move I⟩

variable {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N}

private theorem prob_renaming {g : Equiv.Perm (Config N)} (hg : Renaming g I) (p : Config N → Prop) :
    FiniteEntropy.prob (fun a => p (g (extend2 I a))) = FiniteEntropy.prob fun a => p (extend2 I a) := by
  classical
  let e : ((n : I) → Fin (SizedIndex.size (n : N))) → (n : I) → Fin (SizedIndex.size (n : N)) :=
    fun a n => g (extend2 I a) n
  have comm : ∀ a, extend2 I (e a) = g (extend2 I a) := fun a => funext fun n => by
    by_cases hn : n ∈ I
    · simp [extend2, hn, e]
    · rw [PartitionPathRenaming.agree_off_iff.1 (hg.1 _) n hn]
      simp [extend2, hn]
  have inj : Function.Injective e := fun a b h => funext fun n => by
    have := congrFun (g.injective ((comm a).symm.trans (h ▸ comm b))) n
    simpa [extend2] using this
  unfold FiniteEntropy.prob
  congr 2
  exact Finset.card_bijective e inj.bijective_of_finite fun a => by simp [comm]

private theorem prob_pair_eq_mul_of_partition_add {α β : Type} (f : Config N → α) (f' : Config N → β)
    (h : partitionEntropy I (Setoid.ker f ⊓ Setoid.ker f') = partitionEntropy I (Setoid.ker f) +
        partitionEntropy I (Setoid.ker f')) (a : α) (b : β) :
    FiniteEntropy.prob (fun c => (f (extend2 I c), f' (extend2 I c)) = (a, b)) =
      FiniteEntropy.prob (fun c => f (extend2 I c) = a) * FiniteEntropy.prob fun c => f' (extend2 I c) = b := by
  have ker : ∀ {γ : Type} (k : Config N → γ), partitionEntropy I (Setoid.ker k) = FiniteEntropy.H fun c => k (extend2 I c) := fun k =>
    (entropy_eq_quotient_entropy I _).trans (FiniteEntropy.entropy_eq_of_same_fibers fun _ _ => (Quotient.eq (r := Setoid.ker k)).symm)
  have pair : Setoid.ker f ⊓ Setoid.ker f' = Setoid.ker fun ω => (f ω, f' ω) :=
    Setoid.ext fun _ _ => Prod.mk_inj.symm
  rw [pair, ker, ker, ker] at h
  simpa only [Prod.mk_inj] using FiniteEntropy.prob_inter_eq_mul_of_entropy_add h a b

theorem exists_renaming_fix_and_move {Y Y' : CoordIndex N} (hY : Y.On2 I) (hY' : Y'.On2 I) {g : Equiv.Perm (Config N)}
    (hg : Renaming g I) (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y')
    (h' : partitionEntropy I (Y ⊓ Y'.move g) = partitionEntropy I Y + partitionEntropy I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  classical
  have ker : Setoid.ker (fun ω => Quotient.mk Y' (g.symm ω)) = Y'.move g := Setoid.ext fun _ _ => Quotient.eq
  have on := (hg.move_preserves_support_and_count hY').1
  obtain ⟨k, hk, e⟩ := exists_renaming_of_fiberCount_eq I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (on e))) fun ⟨a, b⟩ => by
      have law := prob_pair_eq_mul_of_partition_add (I := I) (Quotient.mk Y) (Quotient.mk Y') (by simpa only
          [Setoid.ker_mk_eq] using h) a b
      have hQuotientAux := prob_pair_eq_mul_of_partition_add (I := I) (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω))
        (by simpa only [Setoid.ker_mk_eq, ker] using h') a b
      rw [show FiniteEntropy.prob (fun c => Quotient.mk Y' (g.symm (extend2 I c)) = b) = _ from
        prob_renaming hg.inv2 fun ω => Quotient.mk Y' ω = b, ← law, FiniteEntropy.prob, FiniteEntropy.prob,
        div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at hQuotientAux
      unfold fiberCount
      convert hQuotientAux.symm
  have back : ∀ ω, (Quotient.mk Y (k.symm ω), Quotient.mk Y' (k.symm ω)) =
      (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)) := fun ω => by simpa using (e (k.symm ω)).symm
  refine ⟨k, hk, Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩
  · rw [PartitionPathRenaming.move_iff, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).1, (Prod.mk.inj (back ω')).1]
  · rw [PartitionPathRenaming.move_iff, PartitionPathRenaming.move_iff, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).2,
      (Prod.mk.inj (back ω')).2]

theorem exists_move_to_disjoint_support {I : Finset CoordSlot} {Y Y' : CoordIndex CoordSlot} (hY : Y.On2 I) (hY' : Y'.On2 I)
    (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    ∃ (k : finiteRenamingGroup CoordSlot) (I' : Finset CoordSlot), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).On2 I' := by
  obtain ⟨I', g, hd, hg, hPairAux, -⟩ := exists_disjoint_support_renaming I
  have left : I ⊆ I ∪ I' := Finset.subset_union_left
  have on : (Y'.move g.1).On2 I' := hPairAux.ge.trans ((CoordIndex.move_le_move_iff _).2 hY')
  obtain ⟨k, hk, keep, move⟩ := exists_renaming_fix_and_move ((PartitionPathRenaming.agree_on_antitone left).trans hY)
    ((PartitionPathRenaming.agree_on_antitone left).trans hY') hg
    (by rw [entropy_eq_of_support_subset left (le_inf hY hY'), entropy_eq_of_support_subset left hY,
        entropy_eq_of_support_subset left hY', h])
    (by rw [entropy_inf_of_disjoint_support hd hY on, entropy_eq_of_support_subset left hY,
        entropy_eq_of_support_subset Finset.subset_union_right on])
  exact ⟨⟨k, _, hk⟩, I', hd, keep, move ▸ on⟩

end AuxiliaryTheory.PartitionRenaming
