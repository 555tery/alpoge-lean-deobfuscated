/- Reading edition
Relates the binary code ∑ 2^(n−1−j) of a finite index set to lexicographic order of its
sorted entries, showing invariance under strictly monotone reindexing and injectivity of
the code.
-/

import Mathlib
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder

namespace SchemeGeometry

namespace MonomialInvariant

private theorem sort_image_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq β] (f : α → β) (hf : StrictMono f) (s : Finset α) :
    (s.image f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  have hlt' : List.Pairwise (· < ·) ((s.image f).sort (· ≤ ·)) :=
    (Finset.sortedLT_sort (s.image f)).pairwise
  have hStepEq13 : List.Pairwise (· < ·) ((s.sort (· ≤ ·)).map f) :=
    (Finset.sortedLT_sort s).pairwise.map f (fun _ _ hab => hf hab)
  refine List.Pairwise.eq_of_mem_iff hlt' hStepEq13 ?_
  intro b
  simp [Finset.mem_sort]

theorem sortedVals_image_strictMono {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J : Finset (Fin n)) :
    sortedPositions (J.image φ) = (J.sort (· ≤ ·)).map (fun j => ((φ j : Fin n') : ℕ)) := by
  rw [sorted_positions_def, sort_image_strictMono φ hφ J, List.map_map]
  rfl

theorem lex_map_strictMono_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) (l l' : List α) :
    List.Lex (· < ·) (l.map f) (l'.map f) ↔ List.Lex (· < ·) l l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil =>
      simp only [List.map_nil]
      exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    | cons b t =>
      simp only [List.map_nil, List.map_cons]
      exact iff_of_true List.Lex.nil List.Lex.nil
  | cons a s ih =>
    cases l' with
    | nil =>
      simp only [List.map_nil, List.map_cons]
      exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    | cons b t =>
      simp only [List.map_cons, List.cons_lex_cons_iff]
      constructor
      · rintro (h | ⟨h, h2⟩)
        · exact Or.inl (hf.lt_iff_lt.mp h)
        · exact Or.inr ⟨hf.injective h, (ih t).mp h2⟩
      · rintro (h | ⟨rfl, h2⟩)
        · exact Or.inl (hf h)
        · exact Or.inr ⟨rfl, (ih t).mpr h2⟩

theorem lex_sortedVals_image_iff {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J J' : Finset (Fin n)) :
    List.Lex (· < ·) (sortedPositions (J.image φ)) (sortedPositions (J'.image φ)) ↔
      List.Lex (· < ·) (sortedPositions J) (sortedPositions J') := by
  have hg : StrictMono (fun j : Fin n => ((φ j : Fin n') : ℕ)) :=
    fun a b h => Fin.val_strictMono (hφ h)
  have h1 := lex_map_strictMono_iff _ hg (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have h2 := lex_map_strictMono_iff (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  rw [sortedVals_image_strictMono φ hφ J, sortedVals_image_strictMono φ hφ J',
    sorted_positions_def, sorted_positions_def]
  exact h1.trans h2.symm

theorem sortedLex_strictMono_invariance : sortedPositionsLexReindexing :=
  fun _ _ f hf J J' _ => (lex_sortedVals_image_iff f hf J J').symm

theorem exists_min_diff_iff {α : Type*} [LinearOrder α] [DecidableEq α] (s t : Finset α) :
    (∃ a ∈ s, a ∉ t ∧ ∀ b ∈ t, b ∉ s → a < b) ↔
      (∃ a ∈ s, a ∉ t ∧ ∀ b, b < a → (b ∈ s ↔ b ∈ t)) := by
  constructor
  · rintro ⟨a, haS2, hat, hBoundaryCard⟩
    have haBound : a ∈ (s \ t) ∪ (t \ s) :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haS2, hat⟩)
    have hNonzero : ((s \ t) ∪ (t \ s)).Nonempty := ⟨a, haBound⟩
    have hMem37 : ((s \ t) ∪ (t \ s)).min' hNonzero ∈ (s \ t) ∪ (t \ s) :=
      Finset.min'_mem _ hNonzero
    have hAux : ((s \ t) ∪ (t \ s)).min' hNonzero ∈ s ∧ ((s \ t) ∪ (t \ s)).min' hNonzero ∉ t := by
      rcases Finset.mem_union.mp hMem37 with h | h
      · exact ⟨(Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
        exact absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) a haBound)
          (not_le.mpr (hBoundaryCard _ h1 h2))
    refine ⟨((s \ t) ∪ (t \ s)).min' hNonzero, hAux.1, hAux.2, ?_⟩
    intro b hb
    have hbBound2 : b ∉ (s \ t) ∪ (t \ s) := fun h =>
      absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) b h) (not_le.mpr hb)
    constructor
    · intro h
      by_contra h'
      exact hbBound2 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
    · intro h
      by_contra h'
      exact hbBound2 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
  · rintro ⟨a, haS2, hat, hBoundaryCard⟩
    refine ⟨a, haS2, hat, ?_⟩
    intro b hbt hbs
    rcases lt_trichotomy a b with h | rfl | h
    · exact h
    · exact absurd hbt hat
    · exact absurd ((hBoundaryCard b h).mpr hbt) hbs

def reversedIndex (n : ℕ) (j : Fin n) : ℕ := n - 1 - (j : ℕ)

theorem reversedIndex_lt_iff {n : ℕ} (j j' : Fin n) :
    reversedIndex n j < reversedIndex n j' ↔ j' < j := by
  have hj := j.isLt
  have hj' := j'.isLt
  simp only [reversedIndex, Fin.lt_def]
  omega

theorem reversedIndex_injective {n : ℕ} : Function.Injective (reversedIndex n) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have h' : n - 1 - (a : ℕ) = n - 1 - (b : ℕ) := h
  exact Fin.val_injective (by omega)

theorem indexCode_eq_sum_image {n : ℕ} (J : Finset (Fin n)) :
    _root_.SchemeGeometry.boundaryIndexCode J = ∑ e ∈ J.image (reversedIndex n), 2 ^ e := by
  have hinj : ∀ a ∈ J, ∀ b ∈ J, reversedIndex n a = reversedIndex n b → a = b :=
    fun a _ b _ h => reversedIndex_injective h
  rw [Finset.sum_image hinj]
  rfl

theorem indexCode_lt_iff_exists_min_diff {n : ℕ} (J J' : Finset (Fin n)) :
    _root_.SchemeGeometry.boundaryIndexCode J' < _root_.SchemeGeometry.boundaryIndexCode J ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
  simp only [indexCode_eq_sum_image]
  rw [(Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (le_refl 2)).trans
    Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  constructor
  · rintro ⟨e, he, heBound2, hmax⟩
    obtain ⟨a, haJ, rfl⟩ := Finset.mem_image.mp he
    refine ⟨a, haJ, ?_, ?_⟩
    · intro haMem5
      exact heBound2 (Finset.mem_image_of_mem _ haMem5)
    · intro b hb hbNotJ
      have hb1 : reversedIndex n b ∈ J'.image (reversedIndex n) := Finset.mem_image_of_mem _ hb
      have hb2 : reversedIndex n b ∉ J.image (reversedIndex n) := by
        intro hmem
        obtain ⟨c, hc, hImg5⟩ := Finset.mem_image.mp hmem
        have hcb : c = b := reversedIndex_injective hImg5
        rw [hcb] at hc
        exact hbNotJ hc
      exact (reversedIndex_lt_iff b a).mp (hmax _ hb1 hb2)
  · rintro ⟨a, haJ, haMem5, hBoundaryCard⟩
    refine ⟨reversedIndex n a, Finset.mem_image_of_mem _ haJ, ?_, ?_⟩
    · intro hmem
      obtain ⟨c, hc, hImg5⟩ := Finset.mem_image.mp hmem
      have hca : c = a := reversedIndex_injective hImg5
      rw [hca] at hc
      exact haMem5 hc
    · rintro f hf hNotMemR
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
      have hbNotJ : b ∉ J := by
        intro hbNotJ
        exact hNotMemR (Finset.mem_image_of_mem _ hbNotJ)
      exact (reversedIndex_lt_iff b a).mpr (hBoundaryCard b hb hbNotJ)

private theorem lex_iff_exists_min_diff {α : Type*} [LinearOrder α] :
    ∀ (L L' : List α), L.length = L'.length → List.Pairwise (· < ·) L →
      List.Pairwise (· < ·) L' →
      (List.Lex (· < ·) L L' ↔ ∃ a ∈ L, a ∉ L' ∧ ∀ b ∈ L', b ∉ L → a < b) := by
  intro L
  induction L with
  | nil =>
    intro L' hlen _ _
    cases L' with
    | nil =>
      constructor
      · intro h
        cases h
      · rintro ⟨a, ha, -⟩
        simp at ha
    | cons b t => simp at hlen
  | cons a s ih =>
    intro L' hlen hs hL'
    cases L' with
    | nil => simp at hlen
    | cons b t =>
      rw [List.pairwise_cons] at hs hL'
      have hlen' : s.length = t.length := by simpa using hlen
      rw [List.cons_lex_cons_iff]
      rcases lt_trichotomy a b with hab | hab | hab
      · constructor
        · intro _
          refine ⟨a, by simp, ?_, ?_⟩
          · intro hmem
            rcases List.mem_cons.mp hmem with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl b)
            · exact absurd (hL'.1 a h) (not_lt.mpr hab.le)
          · intro y hy _
            rcases List.mem_cons.mp hy with h | h
            · rw [h]
              exact hab
            · exact lt_trans hab (hL'.1 y h)
        · intro _
          exact Or.inl hab
      · subst hab
        have hTail8 := ih t hlen' hs.2 hL'.2
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact absurd h (lt_irrefl _)
          · obtain ⟨x, hxs, hxt, hBoundaryCard⟩ := hTail8.mp h
            refine ⟨x, List.mem_cons.mpr (Or.inr hxs), ?_, ?_⟩
            · intro hx
              rcases List.mem_cons.mp hx with heq | hx
              · rw [heq] at hxs
                exact absurd (hs.1 _ hxs) (lt_irrefl _)
              · exact hxt hx
            · intro y hy hyAux3
              rcases List.mem_cons.mp hy with heq | hy
              · refine absurd ?_ hyAux3
                rw [heq]
                simp
              · exact hBoundaryCard y hy (fun hMem149 => hyAux3 (List.mem_cons.mpr (Or.inr hMem149)))
        · rintro ⟨x, hx, hxn, hBoundaryCard⟩
          refine Or.inr ⟨rfl, hTail8.mpr ?_⟩
          have hxs : x ∈ s := by
            rcases List.mem_cons.mp hx with h | h
            · refine absurd ?_ hxn
              rw [h]
              simp
            · exact h
          refine ⟨x, hxs, ?_, ?_⟩
          · intro hxt
            exact hxn (List.mem_cons.mpr (Or.inr hxt))
          · intro y hy hMem149
            refine hBoundaryCard y (List.mem_cons.mpr (Or.inr hy)) ?_
            intro hy'
            rcases List.mem_cons.mp hy' with h | h
            · rw [h] at hy
              exact absurd (hL'.1 _ hy) (lt_irrefl _)
            · exact hMem149 h
      · constructor
        · rintro (h | ⟨h, -⟩)
          · exact absurd h (not_lt.mpr hab.le)
          · rw [h] at hab
            exact absurd hab (lt_irrefl b)
        · rintro ⟨x, hx, hxn, hBoundaryCard⟩
          have hbs : b ∉ a :: s := by
            intro hb
            rcases List.mem_cons.mp hb with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl a)
            · exact absurd (hs.1 b h) (not_lt.mpr hab.le)
          have hxb : x < b := hBoundaryCard b (by simp) hbs
          have hax : a ≤ x := by
            rcases List.mem_cons.mp hx with h | h
            · exact le_of_eq h.symm
            · exact le_of_lt (hs.1 x h)
          exact absurd hxb (not_lt.mpr (le_trans hab.le hax))

theorem indexCode_lt_iff_lex {n : ℕ} (J J' : Finset (Fin n)) (hcard : J.card = J'.card) :
    _root_.SchemeGeometry.boundaryIndexCode J' < _root_.SchemeGeometry.boundaryIndexCode J ↔
      List.Lex (· < ·) (sortedPositions J) (sortedPositions J') := by
  have hlen : (J.sort (· ≤ ·)).length = (J'.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, Finset.length_sort, hcard]
  have hsBound : List.Pairwise (· < ·) (J.sort (· ≤ ·)) := (Finset.sortedLT_sort J).pairwise
  have hSortedPairwise : List.Pairwise (· < ·) (J'.sort (· ≤ ·)) := (Finset.sortedLT_sort J').pairwise
  have hStepEq13 := lex_map_strictMono_iff (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have hA := lex_iff_exists_min_diff (J.sort (· ≤ ·)) (J'.sort (· ≤ ·)) hlen hsBound hSortedPairwise
  have hfin : (∃ a ∈ J.sort (· ≤ ·), a ∉ J'.sort (· ≤ ·) ∧
      ∀ b ∈ J'.sort (· ≤ ·), b ∉ J.sort (· ≤ ·) → a < b) ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
    simp only [Finset.mem_sort]
  rw [sorted_positions_def, sorted_positions_def]
  exact (indexCode_lt_iff_exists_min_diff J J').trans (hfin.symm.trans (hA.symm.trans hStepEq13.symm))

theorem indexCode_injective {n : ℕ} :
    Function.Injective (fun J : Finset (Fin n) => _root_.SchemeGeometry.boundaryIndexCode J) := by
  intro J J' h
  have hIndexJ := indexCode_eq_sum_image J
  have hJ' := indexCode_eq_sum_image J'
  have h1 : (∑ e ∈ J.image (reversedIndex n), 2 ^ e) = (∑ e ∈ J'.image (reversedIndex n), 2 ^ e) := by
    rw [← hIndexJ, ← hJ']
    exact h
  exact Finset.image_injective reversedIndex_injective (Finset.geomSum_injective (le_refl 2) h1)

end MonomialInvariant

end SchemeGeometry
