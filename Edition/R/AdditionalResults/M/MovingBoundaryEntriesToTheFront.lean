/- Reading edition
Constructs index maps for moving a list entry to the front and proves that this reordering
preserves and reflects both boundary and center normal crossings.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

variable {α : Type*}

def moveToFront (E : List α) (j : ℕ) : List α :=
  match E[j]? with
  | some a => a :: E.eraseIdx j
  | none => E

theorem move_to_front_eq_cons_erase_idx (E : List α) (j : ℕ) (hj : j < E.length) :
    moveToFront E j = (E[j]'hj) :: E.eraseIdx j := by
  simp [moveToFront, List.getElem?_eq_getElem hj]

theorem length_move_to_front (E : List α) (j : ℕ) (hj : j < E.length) :
    (moveToFront E j).length = E.length := by
  rw [move_to_front_eq_cons_erase_idx E j hj, List.length_cons,
    List.length_eraseIdx_add_one hj]

def originalIndex (j : ℕ) : ℕ → ℕ
  | 0 => j
  | (i + 1) => if i < j then i else i + 1

theorem original_index_zero (j : ℕ) : originalIndex j 0 = j := rfl

theorem original_index_succ (j i : ℕ) : originalIndex j (i + 1) = if i < j then i else i + 1 := rfl

theorem original_index_injective (j : ℕ) : Function.Injective (originalIndex j) := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ i =>
      exfalso
      simp only [originalIndex] at hab
      split_ifs at hab <;> omega
  | succ i =>
    cases b with
    | zero =>
      exfalso
      simp only [originalIndex] at hab
      split_ifs at hab <;> omega
    | succ i' =>
      simp only [originalIndex] at hab
      split_ifs at hab <;> omega

theorem original_index_lt_length (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) : originalIndex j i < E.length := by
  cases i with
  | zero => exact hj
  | succ n =>
    show (if n < j then n else n + 1) < E.length
    split <;> omega

theorem get_elem_move_to_front (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < (moveToFront E j).length) :
    (moveToFront E j)[i]'hi =
      E[originalIndex j i]'(original_index_lt_length E j hj i (by
        rw [length_move_to_front E j hj] at hi; exact hi)) := by
  have hi' : i < E.length := by rw [length_move_to_front E j hj] at hi; exact hi
  have hlt : originalIndex j i < E.length := original_index_lt_length E j hj i hi'
  have key : (moveToFront E j)[i]? = E[originalIndex j i]? := by
    rw [move_to_front_eq_cons_erase_idx E j hj]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, original_index_zero, List.getElem?_eq_getElem hj]
    | succ m =>
      rw [List.getElem?_cons_succ, original_index_succ]
      by_cases hm : m < j
      · rw [if_pos hm]
        simp [List.getElem?_eraseIdx_of_lt, hm]
      · rw [if_neg hm]
        have hm' : j ≤ m := by omega
        simp [List.getElem?_eraseIdx_of_ge, hm']
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt] at key
  exact Option.some.inj key

def movedIndex (j : ℕ) (i : ℕ) : ℕ := if i = j then 0 else if i < j then i + 1 else i

theorem moved_index_self (j : ℕ) : movedIndex j j = 0 := by
  simp [movedIndex]

theorem moved_index_injective (j : ℕ) : Function.Injective (movedIndex j) := by
  intro a b hab
  simp only [movedIndex] at hab
  split_ifs at hab <;> omega

theorem moved_index_lt_length (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ) (hi : i < E.length) :
    movedIndex j i < (moveToFront E j).length := by
  rw [length_move_to_front E j hj]
  show (if i = j then 0 else if i < j then i + 1 else i) < E.length
  split_ifs <;> omega

theorem get_elem_eq_get_elem_moved_index (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) :
    E[i]'hi = (moveToFront E j)[movedIndex j i]'(moved_index_lt_length E j hj i hi) := by
  rcases lt_trichotomy i j with h | h | h
  · have hb : movedIndex j i = i + 1 := by
      simp only [movedIndex]
      split_ifs <;> omega
    simp [move_to_front_eq_cons_erase_idx E j hj, hb, List.getElem_eraseIdx_of_lt, h]
  · subst h
    simp only [move_to_front_eq_cons_erase_idx E _ hj, moved_index_self, List.getElem_cons_zero]
  · have hb : movedIndex j i = i := by
      simp only [movedIndex]
      split_ifs <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hjk : j ≤ k := by omega
    simp [move_to_front_eq_cons_erase_idx E j hj, hb, List.getElem_eraseIdx_of_ge, hjk]

theorem mem_of_mem_move_to_front (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ moveToFront E j) : D ∈ E := by
  rw [move_to_front_eq_cons_erase_idx E j hj] at hD
  rcases List.mem_cons.mp hD with h1 | h2
  · subst h1
    simp
  · exact List.mem_of_mem_eraseIdx h2

private theorem get_elem_or_mem_erase_idx {β : Type*} (l : List β) (j : ℕ) (a : β)
    (ha : a ∈ l) : l[j]? = some a ∨ a ∈ l.eraseIdx j := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  exact (eq_or_ne i j).imp (fun h => by rw [← h]; exact hi)
    (fun h => List.mem_eraseIdx_iff_getElem?.2 ⟨i, h, hi⟩)

theorem mem_move_to_front_of_mem (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ E) : D ∈ moveToFront E j := by
  rw [move_to_front_eq_cons_erase_idx E j hj]
  rcases get_elem_or_mem_erase_idx E j D hD with h | h
  · rw [List.getElem?_eq_getElem hj] at h
    have hGetEq4 : (E[j]'hj) = D := Option.some.inj h
    rw [hGetEq4]
    exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr h)

theorem boundary_chart_reindex {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : JacobianChart p U m) (a : ℕ → Option (Fin m))
    (E E' : List X.IdealSheafData) (σ : ℕ → ℕ)
    (hinj : Function.Injective σ)
    (hlt : ∀ i, i < E'.length → σ i < E.length)
    (hGetEq4 : ∀ i, ∀ h : i < E'.length, (E'[i]'h) = E[σ i]'(hlt i h))
    (hainj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ i, ∀ h : i < E.length, a i = none → restrictIdeal2 (E[i]'h) U = ⊤)
    (hsome : ∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      restrictIdeal2 (E[i]'h) U = c.coordinateIdeal {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        (a ∘ σ) i = some t → (a ∘ σ) j = some t → i = j) ∧
      (∀ i, ∀ h : i < E'.length, (a ∘ σ) i = none → restrictIdeal2 (E'[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E'.length, ∀ t : Fin m, (a ∘ σ) i = some t →
        restrictIdeal2 (E'[i]'h) U = c.coordinateIdeal {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t CanMatch hjAux
    simp only [Function.comp_apply] at CanMatch hjAux
    exact hinj (hainj (σ i) (hlt i hi) (σ j) (hlt j hj) t CanMatch hjAux)
  · intro i h hn
    simp only [Function.comp_apply] at hn
    rw [hGetEq4 i h]
    exact hnone (σ i) (hlt i h) hn
  · intro i h t ht
    simp only [Function.comp_apply] at ht
    rw [hGetEq4 i h]
    exact hsome (σ i) (hlt i h) t ht

theorem simple_normal_crossings_move_to_front {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : IsSimpleNormalCrossings p E) :
    IsSimpleNormalCrossings p (moveToFront E j) := by
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hE.1 D (mem_of_mem_move_to_front E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    have hlen : (moveToFront E j).length = E.length := length_move_to_front E j hj
    have hlt : ∀ i, i < (moveToFront E j).length → originalIndex j i < E.length := by
      intro i hi
      refine original_index_lt_length E j hj i ?_
      rw [hlen] at hi
      exact hi
    have hGetEq4 : ∀ i, ∀ h : i < (moveToFront E j).length,
        ((moveToFront E j)[i]'h) = E[originalIndex j i]'(hlt i h) :=
      fun i h => get_elem_move_to_front E j hj i h
    obtain ⟨hLeft20, hMid4, hRight16⟩ := boundary_chart_reindex c a E (moveToFront E j) (originalIndex j)
      (original_index_injective j) hlt hGetEq4 h1 h2 h3
    exact ⟨U, hxU, m, c, a ∘ originalIndex j, hLeft20, hMid4, hRight16⟩

theorem snc_of_move_to_front {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : IsSimpleNormalCrossings p (moveToFront E j)) :
    IsSimpleNormalCrossings p E := by
  obtain ⟨hOff2, hPoint4⟩ := hE
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hOff2 D (mem_move_to_front_of_mem E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hPoint4 x
    refine ⟨U, hxU, m, c, a ∘ movedIndex j, ?_, ?_, ?_⟩
    · intro i hi i' hi' t hti haSome
      have hb := h1 (movedIndex j i) (moved_index_lt_length E j hj i hi) (movedIndex j i')
        (moved_index_lt_length E j hj i' hi') t hti haSome
      exact moved_index_injective j hb
    · intro i hi hnone
      rw [get_elem_eq_get_elem_moved_index E j hj i hi]
      exact h2 (movedIndex j i) (moved_index_lt_length E j hj i hi) hnone
    · intro i hi t hsome
      rw [get_elem_eq_get_elem_moved_index E j hj i hi]
      exact h3 (movedIndex j i) (moved_index_lt_length E j hj i hi) t hsome

theorem center_normal_crossings_move_to_front {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hDataZ : CenterHasNormalCrossings p Z E) :
    CenterHasNormalCrossings p Z (moveToFront E j) := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, hZU⟩ := hDataZ x hx
  have hlt : ∀ i, i < (moveToFront E j).length → originalIndex j i < E.length := by
    intro i hi
    rw [length_move_to_front E j hj] at hi
    exact original_index_lt_length E j hj i hi
  have hGetEq4 : ∀ i, ∀ h : i < (moveToFront E j).length,
      ((moveToFront E j)[i]'h) = E[originalIndex j i]'(hlt i h) := by
    intro i h
    exact get_elem_move_to_front E j hj i h
  obtain ⟨hFirstProduct, hSecondProduct, hDeltaLe4⟩ :=
    boundary_chart_reindex c a E (moveToFront E j) (originalIndex j) (original_index_injective j)
      hlt hGetEq4 h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ originalIndex j, S, hFirstProduct, hSecondProduct, hDeltaLe4, hZU⟩

theorem center_crossings_of_move_to_front {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hDataZ : CenterHasNormalCrossings p Z (moveToFront E j)) :
    CenterHasNormalCrossings p Z E := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := hDataZ x hx
  have hlt : ∀ i, i < E.length → movedIndex j i < (moveToFront E j).length :=
    fun i hi => moved_index_lt_length E j hj i hi
  have hGetEq4 : ∀ i, ∀ h : i < E.length,
      (E[i]'h) = (moveToFront E j)[movedIndex j i]'(hlt i h) :=
    fun i h => get_elem_eq_get_elem_moved_index E j hj i h
  obtain ⟨hLeft20, hMid4, hRight16⟩ := boundary_chart_reindex c a (moveToFront E j) E (movedIndex j)
    (moved_index_injective j) hlt hGetEq4 h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ movedIndex j, S, hLeft20, hMid4, hRight16, h4⟩

end SchemeGeometry
