/- Reading edition
Constructs bounded auxiliary tests that equal tags carry equal values using lexicographic
keys and comparison layers, then specializes the result to a single address.
-/

module

public import P.Auxiliary.L.LocalAndTranslatedRepresentationLaws
public import Q.AdditionalResults.B.BinarySortingNetworkKeyConsistency

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def selectedPoint (u : Fin n ⊕ K → F) : ℕ := binaryEncode fun i => u (.inl i)
def selectByKeyOrder (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ selectedPoint u < selectedPoint v then u else v
def lexKey (u : Fin n ⊕ K → F) := toLex (selectedPoint u, Fintype.equivFin _ u)
lemma lex_key_eq_iff {u v : Fin n ⊕ K → F} : lexKey u = lexKey v ↔ u = v :=
  ⟨fun h => by simpa [lexKey] using congrArg (fun a => (ofLex a).2) h, congrArg _⟩
lemma compare_layer_lex_key {u} (l : BinaryVector u × Fin u) (it : BinaryVector u → Fin n ⊕ K → F)
    (h : ∀ p, selectedPoint (it p) = selectedPoint (it (p + l.1)) → it p = it (p + l.1)) :
    compareLayer l (fun p => lexKey (it p)) = fun p => lexKey (selectByKeyOrder (p l.2 = 0) (it p) (it (p + l.1))) := by
  ext1 p
  have := h p
  simp only [compareLayer, selectByKeyOrder]
  rcases lt_trichotomy (selectedPoint (it p)) (selectedPoint (it (p + l.1))) with k | k | k
  · have : lexKey (it p) ≤ lexKey (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    by_cases e : p l.2 = 0 <;> simp [*]
  · simp [← this k]
  · have : lexKey (it (p + l.1)) ≤ lexKey (it p) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    have k' : ¬ selectedPoint (it p) < selectedPoint (it (p + l.1)) := k.not_gt
    by_cases e : p l.2 = 0 <;> simp [-not_lt, *]

lemma eq_indicator_iff_one_iff {a : F} {p : Prop} : a = indicator2 p ↔ (a = 1 ↔ p) :=
  ⟨fun h => by by_cases p <;> simp [*], fun h => by rw [← h, indicator_eq_one_self]⟩

lemma auxiliary_key_comparator {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : DependsOnOneCoord b) (hu : ∀ k,
    DependsOnOneCoord (u · k))
    (hWitness : ∀ k, DependsOnOneCoord (v · k)) (ho : ∀ k, DependsOnOneCoord (o · k)) : hasSizeBound (13 * (n + card K + 1)) fun x =>
      indicator2 ((selectedPoint (u x) = selectedPoint (v x) → u x = v x) ∧ o x = selectByKeyOrder (b x = 0) (u x) (v x)) := by
  have w : ∀ t, DependsOnOneCoord fun x : ι ⊕ Fin 4 → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  have c := fun (c : F) t => SignedSumProduct.Carry2.binary_lt_with_carry n (fun i => (hu (.inl i)).reindex2 Sum.inl)
    (fun i => (hWitness (.inl i)).reindex2 Sum.inl) (DependsOnOneCoord.const c) (w t)
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and (c 0 0) (indicator_and (c 1 1) (indicator_and
    (atom_relation (w 0) (w 1) (w 2) fun a b c => c = 1 ↔ a ≠ 1 ∧ b = 1)
    (atom_relation (w 0) (hb.reindex2 Sum.inl) (w 3) fun a b c => c = 1 ↔ (b = 0 ↔ a = 1)))))
    (indicator_forall fun k => indicator_and
      (atom_relation (w 2) ((hu k).reindex2 Sum.inl) ((hWitness k).reindex2 Sum.inl) fun a b c => a = 1 → b = c) (indicator_and
      (atom_relation (w 3) ((ho k).reindex2 Sum.inl) ((hu k).reindex2 Sum.inl) fun a b c => a = 1 → b = c)
      (atom_relation (w 3) ((ho k).reindex2 Sum.inl) ((hWitness k).reindex2 Sum.inl) fun a b c => a ≠ 1 → b = c))))
    (fun x => ![indicator2 (selectedPoint (u x) < selectedPoint (v x)), indicator2 (selectedPoint (u x) ≤
        selectedPoint (v x)), indicator2 (selectedPoint (u x) = selectedPoint (v x)),
      indicator2 (b x = 0 ↔ selectedPoint (u x) < selectedPoint (v x))]) fun x a => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (g := ![_, _, _, _]), Fin.forall_fin_succ, selectByKeyOrder]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, eq_indicator_iff_one_iff, IsEmpty.forall_iff, and_true,
    zero_ne_one, and_false, or_false]
  change ((_ ↔ selectedPoint (u x) < selectedPoint (v x)) ∧ (_ ↔ selectedPoint (u x) < selectedPoint (v x) ∨
      selectedPoint (u x) = selectedPoint (v x)) ∧ _ ∧
    (_ ↔ (b x = 0 ↔ _))) ∧ (∀ j, (_ → u x j = v x j) ∧ (_ → o x j = u x j) ∧ (_ → o x j = v x j)) ↔
    ((a 0 = 1 ↔ _) ∧ (a 1 = 1 ↔ _) ∧ (a 2 = 1 ↔ _) ∧ (a 3 = 1 ↔ _)) ∧ _
  generalize selectedPoint (u x) = A, selectedPoint (v x) = B
  refine (and_congr_left' (by grind)).trans (and_congr_right fun h => ?_)
  simp only [h.2.2.1, h.2.2.2, ne_eq, funext_iff, ite_apply]
  grind

lemma exists_shifted_layer_test {T σ : ℕ} (ly : List (BinaryVector (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → BinaryVector σ → Fin n ⊕ K → F), (∀ q k, DependsOnOneCoord (it · q k)) → ∃ Θ : (BinaryVector T → ι → F) → LaurentPoly,
    hasTranslationInvariantSize (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = indicator2 (SlotIndex2 (fun a => (ofLex a).1) ly fun p =>
        lexKey (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  induction ly with
  | nil => exact fun _ _ _ => ⟨_, translated_representation_laws.loc representable_one, fun x _ => by simp [SlotIndex2]⟩
  | cons l gateCoeffs ih =>
    intro ι ad it hi
    obtain ⟨Θ, h1, h2⟩ := ih (ι := ι ⊕ Option (BinaryVector σ × (Fin n ⊕ K))) (fun i => .inl (ad i))
      (fun x q k => x (.inr (some (q, k)))) fun _ _ => DependsOnOneCoord.coord3 _
    let a : BinaryVector T := fun i => l.1 (i.castAdd σ)
    let a' : BinaryVector σ := fun i => l.1 (i.natAdd T)
    have z : DependsOnOneCoord fun x : BinaryVector T × (ι ⊕ Option (BinaryVector σ × (Fin n ⊕ K))) → F =>
        x (0, .inr none) := DependsOnOneCoord.coord3 _
    refine ⟨_, translated_mono_congr (translated_sum_aux (translated_mul (translated_product_of_local
        (indicator_and (atom_relation z z z fun a _ _ => a = 0)
      (indicator_forall fun q : BinaryVector σ => auxiliary_key_comparator (b := fun x => Fin.append (fun i =>
          x (0, .inl (ad i))) q l.2) ?_
      (fun k => (hi q k).reindex2 fun i => (0, .inl i)) (fun k => (hi (q + a') k).reindex2 fun i => (a, .inl i))
      fun k => DependsOnOneCoord.coord3 (0, .inr (some (q, k)))))) h1)) ?_ fun _ => rfl, fun x hx => ?_⟩
    · induction l.2 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [DependsOnOneCoord.coord3 _, z.map fun _ => _]
    · have : 0 < 2 ^ σ := by positivity
      simp; nlinarith
    have h3 := fun b : BinaryVector T → Option (BinaryVector σ × (Fin n ⊕ K)) → F =>
      h2 (fun g => Sum.elim (x g) (b g)) hx
    simp only [h3, prod_boolIndicator, indicator_mul, add_zero, Sum.elim_inl, Sum.elim_inr, hx, SlotIndex2, lex_key_eq_iff]
    have ap : ∀ p : BinaryVector (T + σ), Fin.append (fun i => p (i.castAdd σ)) (fun i => p (i.natAdd T)) = p :=
      fun p => Fin.append_castAdd_natAdd
    refine SignedSumProduct.Carry2.sum_indicator_eq_mul (fun g o => o.elim 0 fun o =>
      selectByKeyOrder (Fin.append g o.1 l.2 = 0) (it (x g) o.1) (it (x (g + a)) (o.1 + a')) o.2) fun b =>
      ⟨fun ⟨k1_2, k2⟩ => ?_, fun ⟨k1_2, k2, hLower8⟩ => ?_⟩
    · have hLower8 := fun p : BinaryVector (T + σ) => (k1_2 fun i => p (i.castAdd σ)).2 fun i => p (i.natAdd T)
      refine ⟨funext₂ fun g o => ?_, fun p => (hLower8 p).1, ?_⟩
      · rcases o with _ | ⟨q, k⟩
        exacts [(k1_2 g).1, congrFun ((k1_2 g).2 q).2 k]
      · rw [compare_layer_lex_key l _ fun p => (hLower8 p).1]
        convert k2 using 3 with p
        rw [(hLower8 p).2, ap]; rfl
    · subst k1_2
      refine ⟨fun g => ⟨rfl, fun q => ⟨?_, rfl⟩⟩, ?_⟩
      · have := k2 (Fin.append g q)
        simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at this
        exact this
      · rw [compare_layer_lex_key l _ k2] at hLower8
        convert hLower8 using 3 with p
        simp only [Option.elim, ap]; rfl

theorem shifted_tag_value_consistency : HasTranslatedTagConsistencyBound :=
    fun ι J CodeBit Kv _ _ _ σ T ad tag val hIndexJ ht hWitness => by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, translated_representation_laws.loc representable_one, fun x _ => by simp⟩
  have hp : 0 < card J := Fintype.card_pos
  obtain ⟨τ, h1, h2, h3⟩ : ∃ τ ≤ σ, card J ≤ 2 ^ τ ∧ 2 ^ τ ≤ 2 * card J := by
    refine ⟨Nat.clog 2 (card J), Nat.clog_le_of_le_pow hIndexJ, Nat.le_pow_clog one_lt_two _, ?_⟩
    rcases (by omega : card J = 1 ∨ 1 < card J) with h | h
    · simp [h]
    · have := Nat.pow_pred_clog_lt_self one_lt_two h
      have k := Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)
      rw [← k, pow_succ]; omega
  obtain ⟨e⟩ : Nonempty (J ↪ BinaryVector τ) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨d, hd⟩ : ∃ d : BinaryVector τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hl, hs⟩ := sortedRowsIndicator.exists_grouping_perm_with_size_bound (T + τ)
  let q := (Fintype.equivFin CodeBit).symm
  obtain ⟨Θ, k1_2, k2⟩ := exists_shifted_layer_test ly ad (fun x p => Sum.elim (fun i => tag x (d p) (q i)) (val x (d p)))
    (by rintro p (k | k); exacts [ht _ _, hWitness _ _])
  refine ⟨Θ, translated_representation_laws.mono k1_2 ?_, fun x hx => (k2 x hx).trans (bool_indicator_congr ?_)⟩
  · rw [mul_comm]
    refine Nat.mul_le_mul ?_ (hl.trans (Nat.pow_le_pow_left (by omega) 2))
    nlinarith [Nat.mul_le_mul_right (card CodeBit + card Kv + 1) h3,
      Nat.mul_pos hp (by omega : 0 < card CodeBit + card Kv + 1)]
  rw [hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  simp only [lex_key_eq_iff]
  simp only [lexKey, ofLex_toLex, selectedPoint, Sum.elim_inl, Comp.binaryEncode_injective.eq_iff, hd.forall]
  have : ∀ u v : CodeBit → F, (fun i => u (q i)) = (fun i => v (q i)) ↔ u = v := fun u v => by
    simp only [funext_iff, q.surjective.forall]
  simp only [this]
  refine ⟨fun H g j g' j' h => ?_, fun H p p' h => by rw [h, H _ _ _ _ h]⟩
  have := H (Fin.append g j) (Fin.append g' j')
  simp only [Fin.append_left, Fin.append_right] at this
  exact funext fun k => congrFun (this h) (.inr k)

theorem tag_value_consistency : HasTagConsistencyBound := fun ι J CodeBit Kv _ _ _ σ tag val hIndexJ ht hWitness => by
  obtain ⟨Θ, h1, h2⟩ := shifted_tag_value_consistency ι J CodeBit Kv σ 0 nofun tag val hIndexJ ht hWitness
  refine congr_fun2 (of_size_le (reindex_vars (local_of_translated h1) Prod.snd) (by simp)) fun x => ?_
  rw [h2 _ nofun]; simp

end
end AuxiliaryTheory.SignedSumProduct
