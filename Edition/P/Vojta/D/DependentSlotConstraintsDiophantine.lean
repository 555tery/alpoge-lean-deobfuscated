/- Reading edition
Builds bounded Diophantine descriptions for conjunctions, coordinate equalities and slot
constraints that apply a family of relations to selected auxiliary coordinates, with
evaluation lemmas for cut out indices.
-/

import P.Vojta.C.ComplexDefinabilityInterfaceStatements
noncomputable section
namespace ArithmeticCore.Vojta.DefinableDependentConnectives
open ArithmeticCore.Vojta MvPolynomial SearchHeights2 Encodable
open scoped Classical

variable {V : Type} {G : ℕ → ℕ}

theorem bounded_definability_mono {b b' : ℕ} {R : (V → ℂ) → Prop} (h : IsBoundedDiophantine b R) (le : b ≤ b') :
    IsBoundedDiophantine b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

theorem boundedDiophantine_congr {b : ℕ} {R S : (V → ℂ) → Prop} (h : IsBoundedDiophantine b R) (e : ∀ y, S y ↔
    R y) : IsBoundedDiophantine b S := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE, fun y => (e y).trans (h y)⟩

theorem boundedDiophantine_and (L : DefinabilityClosure G) {b : ℕ} {R S : (V → ℂ) →
    Prop} (h : IsBoundedDiophantine b R) (h' : IsBoundedDiophantine b S) :
    IsBoundedDiophantine (G (b + 2)) fun y => R y ∧ S y := by
  refine boundedDiophantine_congr (L.all V Bool (fun j => cond j R S) (b + 2) ?_ fun j => ?_) fun y =>
    (⟨fun h j => ?_, fun h => ⟨h true, h false⟩⟩ : (R y ∧ S y) ↔ ∀ j, cond j R S y)
  · rw [Nat.card_eq_fintype_card, Fintype.card_bool]; omega
  · cases j
    · exact bounded_definability_mono h' (Nat.le_add_right _ _)
    · exact bounded_definability_mono h (Nat.le_add_right _ _)
  · cases j
    · exact h.2
    · exact h.1

theorem boundedDiophantine_eq_coords (L : DefinabilityClosure G) (u w : V) :
    IsBoundedDiophantine (G (polynomialSize3 (X true - X false : MvPolynomial Bool ℤ))) fun y : V → ℂ => y u = y w :=
  boundedDiophantine_congr ((L.zero Bool (X true - X false) _ le_rfl).reindex2 fun j => if j then u else w) fun y => by
    simp [sub_eq_zero]

def truncateAndIndexAuxiliaries {W : Type} (n : ℕ) (v : ℕ → Option (V ⊕ W)) (i : ℕ) : Option (V ⊕ Fin n) :=
  if hi : i < n then (v i).map (Sum.map id fun _ => ⟨i, hi⟩) else none

def slotConstraint {W : Type} {n : ℕ} (v : ℕ → Option (V ⊕ W)) (T : W → (V ⊕ Unit → ℂ) → Prop) (i : Fin n)
    (y : V ⊕ Fin n → ℂ) : Prop :=
  (v i).elim True (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))

theorem cutOut_eval_eq {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {y : V → ℂ} {A : W → ℂ} {u : Fin n → ℂ} {i : ℕ}
    (hi : i < n) (h : ∀ j, v i = some (.inr j) → u ⟨i, hi⟩ = A j) :
    (truncateAndIndexAuxiliaries n v i).elim 0 (Sum.elim y u) = (v i).elim 0 (Sum.elim y A) := by
  unfold truncateAndIndexAuxiliaries
  rw [dif_pos hi]
  cases hWitness : v i with
  | none => rfl
  | some s =>
    cases s with
    | inl k => rfl
    | inr j => exact h j hWitness

theorem boundedDiophantine_slotConstraint (L : DefinabilityClosure G) {W : Type} {n b : ℕ} {v : ℕ →
    Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop}
    (hT : ∀ j, IsBoundedDiophantine b (T j)) (hb : G 0 ≤ b) (i : Fin n) : IsBoundedDiophantine b (slotConstraint v T i) := by
  show IsBoundedDiophantine b fun y => (v i).elim True
    (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))
  cases v i with
  | none => exact bounded_definability_mono (L.pure _ True 0) hb
  | some s =>
    cases s with
    | inl k => exact bounded_definability_mono (L.pure _ True 0) hb
    | inr j => exact (hT j).reindex2 (Sum.elim Sum.inl fun _ => Sum.inr i)

theorem slotConstraint_iff {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} {j : W} (hWitness : v i = some (.inr j)) :
    slotConstraint v T i (Sum.elim y u) ↔ T j (Sum.elim y fun _ => u i) := by
  have e : (Sum.elim y u ∘ Sum.elim Sum.inl fun _ => Sum.inr i : V ⊕ Unit → ℂ) = Sum.elim y fun _ => u i :=
    funext fun s => by cases s <;> rfl
  unfold slotConstraint
  rw [hWitness]
  exact Iff.of_eq (congrArg (T j) e)

theorem slotConstraint_of_forall {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} (h : ∀ j, v i = some (.inr j) → T j (Sum.elim y fun _ => u i)) :
    slotConstraint v T i (Sum.elim y u) := by
  cases hWitness : v i with
  | none => simp [slotConstraint, hWitness]
  | some s =>
    cases s with
    | inl k => simp [slotConstraint, hWitness]
    | inr j => exact (slotConstraint_iff hWitness).2 (h j hWitness)

end ArithmeticCore.Vojta.DefinableDependentConnectives
