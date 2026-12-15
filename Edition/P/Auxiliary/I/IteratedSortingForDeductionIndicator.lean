/- Reading edition
Packages sorting availability, combines blockwise and global sorts over many digit rounds,
and assembles a reduction from the deduction indicator to products of sorting gadgets.
-/

module

public import P.Auxiliary.B.BlockSortingPreservesKeyConsistency

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ReductionCalculus
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

def SortingAvailable (N v h s a : ℕ) {X : Type} (P : (X → F) → LaurentPoly) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] (keySeq : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, HasLocalProductExpansion (fun p => binaryEncode fun b => x (p, keySeq b)) (σ x)) ∧ GraphReduces s a (permuteRows σ) P

lemma sortingAvailable_of_le {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    SortingAvailable N v h (N * (5 * (h + τ) + 3)) (N * τ) (pairConsistencyIndicator (J := Fin (2 * N)) (CodeBit :=
        Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ keySeq hI hWitness => exists_sorting_permutation keySeq hI hN hWitness

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → LaurentPoly} {P₂ : (X₂ → F) → LaurentPoly}

def blockSortedInput (σ : (Place2 (2 ^ h + B) β × KeyPayloadIndex L h Kv → F) → Equiv.Perm (Place2 (2 ^ h + B) β))
    (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F) (y : LayeredIndex G (2 ^ h + B) β × KeyPayloadIndex L h Kv) : F :=
  permuteRows σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def uncurryLayered {W : Type} (a : LayeredIndex G B β × W → F) (z : Control G B × Fin (β + 1) × W) : F := a (toLex (z.1, z.2.1), z.2.2)

def globalPermuted {W : Type} (π : (Control G B × Fin (β + 1) × W → F) → Equiv.Perm (Control G B)) (a : LayeredIndex G B β × W → F)
    (y : LayeredIndex G B β × W) : F := permuteRows π (uncurryLayered a) (y.1.1, y.1.2, y.2)

lemma graphReduces_blockSorted {σ : (Place2 (2 ^ h + B) β × KeyPayloadIndex L h Kv → F) → Equiv.Perm (Place2 (2 ^ h + B) β)}
    (H : GraphReduces s₁ a₁ (permuteRows σ) P₁) :
    GraphReduces ((G + 1) * s₁) ((G + 1) * a₁) (blockSortedInput (G := G) σ) (productCopies (Fin (G + 1)) P₁) := by
  refine (((Reduces.abelianProd (Fin (G + 1)) H).mono (by simp) (by simp)).comp
    (fun (x : LayeredIndex G B β × KeyPayloadIndex L h Kv ⊕ LayeredIndex G (2 ^ h + B) β × KeyPayloadIndex L h Kv → F) k =>
      k.2.elim (ext (fun i => x (.inl i)) k.1) fun i => x (.inr (toLex (toLex (k.1, i.1.1), i.1.2), i.2))) ?_).congr
    fun x => ?_
  · rintro ⟨g, i | i⟩
    exacts [(dependsOnOneCoord_extended g i).reindex2 Sum.inl, .coord3 _]
  · simp only [productCopies, prod_boolIndicator, funext_iff, Sum.elim_inl, Sum.elim_inr]
    exact bool_indicator_congr ⟨fun H g i => H (toLex (toLex (g, i.1.1), i.1.2), i.2),
      fun H y => H y.1.1.1 (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma graphReduces_globalPermuted {W : Type} {π : (Control G B × Fin (β + 1) × W → F) → Equiv.Perm (Control G B)}
    (H : GraphReduces s₂ a₂ (permuteRows π) P₂) : GraphReduces s₂ a₂ (globalPermuted π) P₂ := by
  refine (Reduces.comp H (fun (x : LayeredIndex G B β × W ⊕ LayeredIndex G B β × W → F) k =>
    x (k.map (fun z => (toLex (z.1, z.2.1), z.2.2)) fun z => (toLex (z.1, z.2.1), z.2.2))) fun _ => .coord3 _).congr
    fun x => ?_
  simp only [funext_iff, Sum.map_inl, Sum.map_inr]
  exact bool_indicator_congr ⟨fun H z => H (toLex (z.1, z.2.1), z.2.2), fun H y => H (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma card_layeredInput_le (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (LayeredIndex G B β × KeyPayloadIndex L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
  gcongr
  omega

lemma exists_consistency_reduction_rounds (H₁ : SortingAvailable (n * (β + 1)) b h s₁ a₁ P₁) (H₂ :
    SortingAvailable ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (LayeredIndex G B β × KeyPayloadIndex L h Kv → F) → LaurentPoly,
      Reduces (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (productCopies (Fin r) (pair2 (productCopies (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, IncidenceData (r ≤ ·.1.1) x.curry → Φ x = indicator2 (IsKeyConsistent x.curry) := by
  induction r with
  | zero =>
    intro _ B l
    obtain ⟨Φ, h1, h2, h3⟩ := exists_sorted_consistency_circuit (I := LayeredIndex G B β) (CodeBit := Fin L × Fin h) (Kv := Kv)
    have := card_layeredInput_le (G := G) (β := β) hb (show B + 1 ≤ n by omega)
    have e : card (LayeredIndex G B β) * (card (Fin L × Fin h) + card Kv + 1) = card (LayeredIndex G B β × KeyPayloadIndex L h Kv) := by
      rw [Fintype.card_prod (LayeredIndex G B β), Fintype.card_sum, Fintype.card_option, add_assoc]
    exact ⟨Φ, (Reduces.of_dist_le2 h1 h2 fun _ => by simp [productCopies]).mono (by omega) (Nat.zero_le _), by simpa using h3⟩
  | succ r ih =>
    intro l B hB
    rw [add_one_mul] at hB
    obtain ⟨Φ, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := ih (by omega) (2 ^ h + B) (by omega)
    obtain ⟨σ, s1, s2⟩ := H₁ (Place2 (2 ^ h + B) β) (KeyPayloadIndex L h Kv) (fun b => .inl (⟨r, l⟩, b))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, p1, p2⟩ := H₂ (Control G (2 ^ h + B)) (Fin (β + 1) × KeyPayloadIndex L h Kv) (fun b => (.last β, .inl (⟨r, l⟩, b)))
      (by simp; omega) (by simp; omega)
    have c := card_layeredInput_le (G := G) (β := β) hb (show 2 ^ h + B + 1 ≤ n by omega)
    refine ⟨_, ((graphReduces_blockSorted s2).use ((graphReduces_globalPermuted p2).use
        one_le_I_two)).pair_assoc_left.product_copies_succ.mono (by linarith) (by linarith),
      fun x hx => ?_⟩
    have P : SlotIndex2 ⟨r, l⟩ x (fun g => σ (ext x g)) (fun u i t => blockSortedInput σ x (toLex (u, i), t))
        (π (uncurryLayered (blockSortedInput σ x))) :=
      ⟨fun g => s1 _, fun _ _ _ => rfl, p1 (uncurryLayered (blockSortedInput σ x))⟩
    exact (alpha_add_three_le_two_pow_I_two (globalPermuted π (blockSortedInput σ x)) (P.spec.2 hx)).trans (bool_indicator_congr P.spec.1)

variable {J CodeBit : Type} [Fintype J] [Fintype CodeBit]

def layeredKeyPayload (f : LayeredIndex G B β → Option J) (f' : Fin L × Fin h → Option CodeBit) (x : J × (CodeBit ⊕ Kv) ⊕ Unit → F)
    (y : LayeredIndex G B β × KeyPayloadIndex L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma dependsOnOneCoord_embedTable (f : LayeredIndex G B β → Option J) (f' : Fin L × Fin h →
    Option CodeBit) (y : LayeredIndex G B β × KeyPayloadIndex L h Kv) :
    DependsOnOneCoord (layeredKeyPayload f f' · y) := by
  obtain ⟨p, t⟩ := y
  unfold layeredKeyPayload
  dsimp only
  cases f p
  · exact .const _
  rcases t with t | _ | k
  · dsimp only [Sum.elim_inl, Option.elim_some]
    cases f' t
    exacts [.const _, .coord3 _]
  exacts [.const _, .coord3 _]

lemma keyConsistent_embed_eq_deduction {f : LayeredIndex G B β → Option J} {f' : Fin L × Fin h →
    Option CodeBit} (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (CodeBit ⊕ Kv) → F) : indicator2 (IsKeyConsistent (layeredKeyPayload f f'
        (Sum.elim x 0)).curry) = Deduction2 x := by
  have tag : ∀ i j, (∀ t, ((f' t).elim 0 fun t => x (i, .inl t)) = (f' t).elim 0 fun t => x (j, .inl t)) ↔
      ∀ t, x (i, .inl t) = x (j, .inl t) := fun i j => by
    rw [← hf'.forall (p := fun t => (t.elim 0 fun t => x (i, .inl t)) = t.elim 0 fun t => x (j, .inl t))]
    simp [Option.forall]
  refine bool_indicator_congr ⟨fun H i j e k => ?_, fun H p q => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    have := H p q
    simp only [Function.curry, layeredKeyPayload, hp, hq, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
      tag] at this
    exact this trivial trivial e (some k)
  · simp only [Function.curry, layeredKeyPayload]
    rcases f p with _ | i
    · simp
    rcases f q with _ | j
    · simp
    simp only [Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr, tag, Option.forall, true_and]
    exact fun _ _ => H i j

lemma deduction_reduction (H₁ : SortingAvailable (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : SortingAvailable ((G + 1) *
    n) ((β + 1) * b) h s₂ a₂ P₂)
    (hIndexJ : card J ≤ (G + 1) * (B + 1) * (β + 1)) (hWitness : card CodeBit + 1 ≤ L * h) (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    Reduces (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) (Deduction2 (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (productCopies (Fin L) (pair2 (productCopies (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := exists_consistency_reduction_rounds (Kv := Kv) H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := LayeredIndex G B β) (by simpa using hIndexJ)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option CodeBit) (β := Fin L × Fin h) (by simpa using hWitness)
  refine (one_le_I_two.comp_extra_coord _ (dependsOnOneCoord_embedTable (Function.partialInv e) (Function.invFun e'))).congr fun x => ?_
  rw [alpha_add_three_le_two_pow_I_two _ fun _ _ _ _ _ _ _ _ _ t o => absurd t.1.2 o.not_gt]
  exact (keyConsistent_embed_eq_deduction (fun j => ⟨e j, Function.partialInv_left e.injective j⟩)
    (Function.invFun_surjective e'.injective) x).symm

end
end AuxiliaryTheory.SignedSumProduct.ReductionCalculus
