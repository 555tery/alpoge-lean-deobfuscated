/- Reading edition
Pads blocks with binary-coded dummy rows, sorts within and across blocks by digit rank,
and proves the merged ordering preserves key consistency and improves the interval
property by one digit.
-/

module

public import P.Auxiliary.S.SortingPermutationReductions
public import P.Auxiliary.K.KeyConsistencyViaLastActive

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

lemma toLex_lt_toLex_iff {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := Prod.Lex.toLex_lt_toLex

lemma eq_last_of_sorted_block {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H :
    HasLocalProductExpansion f σ) (b i) (c : Fin n)
    (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j)) (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  obtain rfl | l := i.le_last.eq_or_lt
  · rfl
  refine ((H _ _ ((toLex_lt_toLex_iff ..).2 (.inr ⟨rfl, l⟩))).resolve_left fun o => ?_).1
  have place : ∀ j, ∃ u, σ (toLex (b, u)) = toLex (c, j) ∧ u ≠ .last β := fun j => by
    obtain ⟨⟨a, u⟩, e⟩ := σ.surjective (toLex (c, j))
    change σ (toLex (a, u)) = _ at e
    have a1 := H (toLex (a, u)) (toLex (b, i))
    have a2 := H (toLex (b, .last β)) (toLex (a, u))
    rw [e, h2, toLex_lt_toLex_iff] at a1 a2
    have := (h1 j).not_gt
    obtain rfl : a = b := by grind
    exact ⟨u, e, fun r => o.ne (by rw [← r, e, h2])⟩
  choose π p1 p2 using place
  obtain ⟨j, e⟩ := Finite.surjective_of_injective (f := π) (fun j j' e =>
    congrArg Prod.snd ((p1 j).symm.trans (e ▸ p1 j') : (c, j) = (c, j'))) (.last β)
  exact p2 j e

variable {G B β L h : ℕ} {Kv : Type}

abbrev KeyPayloadIndex (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev Place2 (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev Control (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev LayeredIndex (G B β : ℕ) := Control G B ×ₗ Fin (β + 1)

def decodeEntry (r : Fin L) (v : KeyPayloadIndex L h Kv → F) : ℕ := binaryEncode fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → KeyPayloadIndex L h Kv → F} {Y : I' → KeyPayloadIndex L h Kv → F} {src : I' → I}

lemma consistency_iff_of_cover (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p =
    Y q) : IsKeyConsistent Y ↔ IsKeyConsistent X := by
  refine ⟨fun H p q => ?_, fun H p q a b => ?_⟩
  · obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    rw [e, e']
    exact H p' q'
  · have := H (src p) (src q)
    rw [← h1 p a, ← h1 q b] at this
    exact this a b

lemma interval_property_of_sorted [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      decodeEntry r (Y p) ≤ decodeEntry r (Y q) ∧ (decodeEntry r (Y p) = decodeEntry r (Y q) → src p < src q))
    (c : IncidenceData (r.1 + 1 ≤ ·.1.1) X) : IncidenceData (r.1 ≤ ·.1.1) Y := by
  intro p q u l1 hRoutingLowerBound a1 a2 a3 hDigitsAgree ⟨t, j⟩ ht
  obtain ⟨hScaledNOneLeKZeroMulTwoPowT, hAMulNOneLeTagCapacity⟩ := h2 p q l1 a1 a2
  obtain ⟨hFirstIndexCardLeTwoPowT, hFirstCostLeSize⟩ := h2 q u hRoutingLowerBound a2 a3
  have e : decodeEntry r (Y p) = decodeEntry r (Y u) := congrArg binaryEncode (funext fun b => hDigitsAgree (r, b) le_rfl)
  obtain e' | ht := ht.eq_or_lt
  · obtain rfl : r = t := Fin.ext e'
    exact congrFun (binaryEncode_injective (hScaledNOneLeKZeroMulTwoPowT.antisymm (e ▸ hFirstIndexCardLeTwoPowT))) j
  have := c _ _ _ (hAMulNOneLeTagCapacity (by omega)) (hFirstCostLeSize (by omega))
  rw [← h1 p a1, ← h1 q a2, ← h1 u a3] at this
  exact this a1 a2 a3 (fun t o => hDigitsAgree t (Nat.le_of_succ_le o)) _ ht
end

lemma succ_le_pow_add_succ : B + 1 ≤ 2 ^ h + B + 1 := by simp

def ext (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F) (g : Fin (G + 1)) (y : Place2 (2 ^ h + B) β × KeyPayloadIndex L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => binaryDecode h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma dependsOnOneCoord_extended (g : Fin (G + 1)) (y : Place2 (2 ^ h + B) β × KeyPayloadIndex L h Kv) : DependsOnOneCoord (ext · g y) :=
  DependsOnOneCoord.dite2 (fun _ => .coord3 _) fun _ => .const _

lemma extended_apply_low (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE succ_le_pow_add_succ b, i), t) = x (toLex (toLex (g, b), i), t) := dite_eq_left b.2

lemma extended_apply_high (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => binaryDecode h (b.1 - (B + 1)) t.2) 0 := dite_eq_right (not_lt.2 o)

structure SlotIndex2 (r : Fin L) (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F) (σ : Fin (G + 1) →
    Equiv.Perm (Place2 (2 ^ h + B) β))
    (a : Control G (2 ^ h + B) → Fin (β + 1) → KeyPayloadIndex L h Kv → F) (ρ : Equiv.Perm (Control G (2 ^ h + B))) : Prop where
  hσ : ∀ g, HasLocalProductExpansion (fun p => decodeEntry r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : HasLocalProductExpansion (fun u => decodeEntry r (a u (.last β))) ρ

namespace SlotIndex2
variable {r : Fin L} {x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F} {σ : Fin (G + 1) → Equiv.Perm (Place2 (2 ^ h + B) β)}
  {a : Control G (2 ^ h + B) → Fin (β + 1) → KeyPayloadIndex L h Kv → F} {ρ : Equiv.Perm (Control G (2 ^ h + B))}
  (P : SlotIndex2 r x σ a ρ)
include P

lemma to_combined_input {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE succ_le_pow_add_succ c, j) := by
  rw [P.ha] at o
  generalize σ _ _ = y at o ⊢
  exact ⟨⟨y.1, not_le.1 fun q => zero_ne_one ((extended_apply_high _ _ _ _ _ q).symm.trans o)⟩, y.2, rfl⟩

lemma rank_eq_last_of_active {u i} (o : a u i (.inr none) = 1) : decodeEntry r (a u i) = decodeEntry r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, e⟩ := P.to_combined_input o
  have lt : decodeEntry r (a (toLex (g, b)) i) < 2 ^ h := binaryEncode_lt_two_pow _
  rw [P.ha, P.ha]
  refine eq_last_of_sorted_block (P.hσ g) b i ⟨decodeEntry r (a (toLex (g, b)) i) + (B + 1), by omega⟩
    (fun k => e.trans_lt ((toLex_lt_toLex_iff ..).2 (.inl (Nat.lt_add_left _ c.2)))) fun k => ?_
  rw [← P.ha]
  refine (congrArg binaryEncode (funext fun t => (extended_apply_high _ _ _ _ _ (by simp; omega)).trans ?_)).trans
      (binaryEncode_binaryDecode lt)
  simp only [Sum.elim_inl, Nat.add_sub_cancel]

lemma order {p q : LayeredIndex G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : decodeEntry r (a (ρ p.1) p.2) < decodeEntry r (a (ρ q.1) q.2) ∨
      decodeEntry r (a (ρ p.1) p.2) = decodeEntry r (a (ρ q.1) q.2) ∧ toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  rw [P.rank_eq_last_of_active a1, P.rank_eq_last_of_active a2, toLex_lt_toLex_iff]
  rcases (toLex_lt_toLex_iff p.1 q.1 p.2 q.2).1 l with o | o
  · exact (P.hρ _ _ o).imp id (.imp id .inl)
  · exact .inr ⟨o.1 ▸ rfl, .inr ⟨o.1 ▸ rfl, o.2⟩⟩

lemma lineDiagonalTensor : ∃ src : Control G (2 ^ h + B) → Fin (β + 1) → LayeredIndex G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → decodeEntry r (a u i) = decodeEntry r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! hbStep formSign k using fun g b i => P.to_combined_input (g := g) (b := b) (i := i)
  refine ⟨fun u i => toLex (toLex (u.1, hbStep u.1 u.2 i), formSign u.1 u.2 i), fun u i o => ?_, fun u i v j a1 a2 e l => ?_⟩
  · exact (P.ha ..).trans ((congrArg _ (k _ _ _ o)).trans (funext fun t => extended_apply_low ..))
  obtain ⟨⟨γ, u⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨γ', v⟩, rfl⟩ := toLex.surjective v
  simp only [toLex_lt_toLex_iff, toLex_inj, Prod.mk.injEq] at l ⊢
  by_cases q : γ < γ'
  · exact .inl (.inl q)
  obtain rfl : γ = γ' := by tauto
  rw [P.ha, P.ha] at e
  have := ((P.hσ γ (toLex (u, i)) (toLex (v, j)) ((toLex_lt_toLex_iff ..).2 (by tauto))).resolve_left e.not_lt).2
  rw [k _ _ _ a1, k _ _ _ a2, toLex_lt_toLex_iff] at this
  exact this.imp (fun o => .inr ⟨rfl, o⟩) fun o => ⟨⟨rfl, Fin.castLE_injective _ o.1⟩, o.2⟩

lemma jet_block_map_eq_top (p : LayeredIndex G B β) : ∃ u : LayeredIndex G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨y, e⟩ := (σ p.1.1).surjective (toLex (Fin.castLE succ_le_pow_add_succ p.1.2, p.2))
  obtain ⟨g, e'⟩ := ρ.surjective (toLex (p.1.1, y.1))
  exact ⟨(g, y.2), (e' ▸ (P.ha ..).trans ((congrArg _ e).trans (funext fun t => extended_apply_low ..))).symm⟩

theorem spec : (IsKeyConsistent (fun p : LayeredIndex G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ IsKeyConsistent x.curry) ∧
    (IncidenceData (r.1 + 1 ≤ ·.1.1) x.curry → IncidenceData (r.1 ≤ ·.1.1) fun p : LayeredIndex G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, s1, s2⟩ := P.lineDiagonalTensor
  refine ⟨consistency_iff_of_cover (fun p => s1 _ _) P.jet_block_map_eq_top, interval_property_of_sorted r (fun p =>
      s1 _ _) fun p q l a1 a2 => ?_⟩
  have o := P.order l a1 a2
  exact ⟨o.elim (·.le) (·.1.le), fun e => s2 _ _ _ _ a1 a2 e (o.resolve_left e.not_lt).2⟩
end SlotIndex2

end
end AuxiliaryTheory.SignedSumProduct.ReductionCalculus
