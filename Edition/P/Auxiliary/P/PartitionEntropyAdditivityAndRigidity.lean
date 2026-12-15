/- Reading edition
Derives entropy additivity for partitions with disjoint supports and shows that comparable
supported partitions with equal entropy coincide.
-/

module

public import P.Auxiliary.C.ConfigurationMixingAndPartitionSupport
public import P.Auxiliary.F.FiniteUniformEntropy

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PartitionPathTheory
open PartitionPathRenaming

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem prob_pos_of_witness {p : A → Prop} {a : A} (h : p a) : 0 < FiniteEntropy.prob p := by
  unfold FiniteEntropy.prob
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simpa using h⟩)) ?_
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)

private theorem fiber_prob_pos (f : A → α) (a : A) : 0 < FiniteEntropy.prob fun u => f u = f a := prob_pos_of_witness (a := a) rfl

private theorem prob_prod_and (p : A → Prop) (q : B → Prop) :
    FiniteEntropy.prob (fun z : A × B => p z.1 ∧ q z.2) = FiniteEntropy.prob p * FiniteEntropy.prob q := by
  classical
  unfold FiniteEntropy.prob
  rw [div_mul_div_comm, Fintype.card_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext z
  simp

theorem entropy_prod_eq_add [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    FiniteEntropy.H (fun z : A × B => (f z.1, g z.2)) = FiniteEntropy.H f + FiniteEntropy.H g := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hNegLogFiberEq : ∀ z : A × B, -Real.log (FiniteEntropy.prob fun z' : A × B => (f z'.1, g z'.2) = (f z.1, g z.2)) =
      -Real.log (FiniteEntropy.prob fun a => f a = f z.1) + -Real.log (FiniteEntropy.prob fun b => g b = g z.2) := fun z => by
    simp only [Prod.mk.injEq]
    rw [prob_prod_and (fun a => f a = f z.1) fun b => g b = g z.2,
      Real.log_mul (fiber_prob_pos f _).ne' (fiber_prob_pos g _).ne', neg_add]
  rw [FiniteEntropy.entropy_eq_average_neg_log, FiniteEntropy.entropy_eq_average_neg_log f, FiniteEntropy.entropy_eq_average_neg_log g]
  simp only [hNegLogFiberEq, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  field_simp

theorem determined_of_entropy_le {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a') (e : FiniteEntropy.H f ≤ FiniteEntropy.H g)
    {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hsub : ∀ b, (Finset.univ.filter fun u => f u = f b) ⊆ Finset.univ.filter fun u => g u = g b :=
    fun b u hu => by simpa using h u b (by simpa using hu)
  have hpr : ∀ b, (FiniteEntropy.prob fun u => f u = f b) ≤ FiniteEntropy.prob fun u => g u = g b := fun b => by
    unfold FiniteEntropy.prob
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hA.le
    convert Finset.card_le_card (hsub b)
  have hle : ∀ b ∈ Finset.univ, -Real.log (FiniteEntropy.prob fun u => g u = g b) ≤ -Real.log (FiniteEntropy.prob fun u => f u = f b) :=
    fun b _ => neg_le_neg (Real.log_le_log (fiber_prob_pos f b) (hpr b))
  rw [FiniteEntropy.entropy_eq_average_neg_log, FiniteEntropy.entropy_eq_average_neg_log, div_le_div_iff_of_pos_right hA] at e
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) e) a' (Finset.mem_univ _)
  have hcard := Real.log_injOn_pos (fiber_prob_pos g a') (fiber_prob_pos f a') (neg_injective heq)
  unfold FiniteEntropy.prob at hcard
  rw [div_left_inj' hA.ne', Nat.cast_inj] at hcard
  have hFinsetEq := Finset.eq_of_subset_of_card_le (hsub a') (by convert hcard.le)
  have : a ∈ Finset.univ.filter fun u => f u = f a' := by rw [hFinsetEq]; simpa using hg
  simpa using this

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' : Finset N} {Y Y' : CoordIndex N}

theorem agree_on_extend (I : Finset N) (ω : Config N) : agreeOn I (extend2 I fun n => ω n) ω :=
  agree_on_iff.2 fun n hn => by simp [extend2, hn]

theorem entropy_eq_quotient_entropy (I : Finset N) (Y : CoordIndex N) :
    partitionEntropy I Y = FiniteEntropy.H fun a : (n : I) → Fin (SizedIndex.size (n : N)) => Quotient.mk Y (extend2 I a) := by
  rw [partitionEntropy, FiniteEntropy.entropy_eq_average_neg_log, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.nnratCast_dens, FiniteEntropy.prob]
  congr 5
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨Y.symm', Y.symm'⟩

theorem entropy_antitone (I : Finset N) (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y := by
  rw [entropy_eq_quotient_entropy, entropy_eq_quotient_entropy]
  exact FiniteEntropy.entropy_le_of_determined fun _ _ e => Quotient.sound (h (Quotient.exact e))

theorem entropy_top (I : Finset N) : partitionEntropy I (⊤ : CoordIndex N) = 0 := by
  rw [partitionEntropy]
  exact Finset.expect_eq_zero fun a _ => by simp

theorem eq_of_le_of_entropy_le (hY : Y.On2 I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') : Y = Y' := by
  rw [entropy_eq_quotient_entropy, entropy_eq_quotient_entropy] at e
  refine le_antisymm h fun a b hab => ?_
  have ha := hY (agree_on_extend I a)
  have hb := hY (agree_on_extend I b)
  have key := determined_of_entropy_le (fun _ _ e => Quotient.sound (h (Quotient.exact e))) e
    (a := fun n => a n) (a' := fun n => b n) (Quotient.sound (Y'.trans (h ha) (Y'.trans hab (Y'.symm (h hb)))))
  exact Y.trans (Y.symm ha) (Y.trans (Quotient.exact key) hb)

theorem entropy_inf_of_disjoint_support (hd : Disjoint I I') (hY : Y.On2 I) (hY' : Y'.On2 I') :
    partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (SizedIndex.size n)) hd
  have left : ∀ z, Y (extend2 (I ∪ I') (e z)) (extend2 I z.1) := fun z => hY (agree_on_iff.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_left _ hn
    rw [extend2, extend2, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_left _ hd hn hn')
  have right : ∀ z, Y' (extend2 (I ∪ I') (e z)) (extend2 I' z.2) := fun z => hY' (agree_on_iff.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_right _ hn
    rw [extend2, extend2, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_right _ hd hn hn')
  rw [entropy_eq_quotient_entropy, entropy_eq_quotient_entropy, entropy_eq_quotient_entropy, ← entropy_prod_eq_add,
      ← FiniteEntropy.entropy_comp_equiv e]
  refine FiniteEntropy.entropy_eq_of_same_fibers fun z z' => ?_
  simp only [Prod.mk.injEq, Function.comp_apply, Quotient.eq]
  exact ⟨fun h => ⟨Y.trans (left z) (Y.trans h.1 (Y.symm (left z'))),
      Y'.trans (right z) (Y'.trans h.2 (Y'.symm (right z')))⟩,
    fun h => ⟨Y.trans (Y.symm (left z)) (Y.trans h.1 (left z')),
      Y'.trans (Y'.symm (right z)) (Y'.trans h.2 (right z'))⟩⟩

theorem entropy_eq_of_support_subset (h : I ⊆ I') (hY : Y.On2 I) : partitionEntropy I' Y = partitionEntropy I Y := by
  have := entropy_inf_of_disjoint_support (I' := I' \ I) (Y' := ⊤) Finset.disjoint_sdiff hY le_top
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, entropy_top, add_zero] at this

end AuxiliaryTheory.PartitionPathTheory
