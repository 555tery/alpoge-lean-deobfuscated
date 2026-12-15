/- Reading edition
Constructs an injective ranking prioritizing a chosen subset and assembles finite families
whose designated partial derivatives are nonzero while later partial derivatives vanish.
-/

module
public import P.Consequences.L.LocalRestrictionAndPointHeightInputs

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open IntermediateField

namespace OrderedDerivativeFamilies
section Kernel
variable {k L : Type} [Field k] [Field L] [Algebra k L]

private def derivationConstantField3 (D : Derivation k L L) : IntermediateField k L where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    exact D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

private theorem derivation_zero_on_adjoin2 (D : Derivation k L L) {S : Set L} (hS : ∀ s ∈ S, D s = 0)
    {u : L}
    (hu : u ∈ adjoin k S) : D u = 0 :=
  (adjoin_le_iff.mpr (fun s hs => hS s hs) : adjoin k S ≤ derivationConstantField3 D) hu

end Kernel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {M : Type}
  [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M))

private theorem other_pd_zero_on_single_copy {i i' : M} (h : i' ≠ i) {u : P.L}
    (hu : u ∈ P.sub2 (insert (.inr i) (Set.range Sum.inl))) : P.pd (.inr i') u = 0 := by
  refine derivation_zero_on_adjoin2 (P.pd (.inr i')) ?_ hu
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_range] at hs
  obtain ⟨p, hp, f, rfl⟩ := hs
  have hNonzero : (Sum.inr i' : 𝓑.Index2 ⊕ M) ≠ p := by
    rcases hp with rfl | ⟨a, rfl⟩
    · simpa using h
    · simp
  simp only [P.pd_apply_x, hNonzero, ↓reduceIte]

open Classical in
private def augmentedCandidates [Fintype M] (r : M → ℕ) (exceptionalSets : M → Finset P.L) (candidates : Finset K)
    (R : M → Finset P.L) (i : M) :
    Finset P.L :=
  exceptionalSets i ∪ candidates.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ∪
    (Finset.univ.filter fun l => r l < r i).image
      (fun l => P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∪ R i

open Classical in
private theorem base_union_image_subset_stage [Fintype M] (r : M → ℕ) (exceptionalSets : M → Finset P.L) (candidates : Finset K)
    (R : M → Finset P.L) (i : M) :
    exceptionalSets i ∪ candidates.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ augmentedCandidates P r
        exceptionalSets candidates R i :=
  fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

open Classical in
private theorem earlier_parameter_diff_mem_stage [Fintype M] (r : M → ℕ) (exceptionalSets : M → Finset P.L) (candidates : Finset K)
    (R : M → Finset P.L)
    {i l : M} (h : r l < r i) : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ augmentedCandidates P r exceptionalSets candidates R i := by
  unfold augmentedCandidates
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.mpr ⟨l, by simpa using h, rfl⟩

open Classical in
private theorem extra_mem_stage [Fintype M] (r : M → ℕ) (exceptionalSets : M → Finset P.L) (candidates : Finset K)
    (R : M → Finset P.L)
    {i : M} {u : P.L} (h : u ∈ R i) : u ∈ augmentedCandidates P r exceptionalSets candidates R i :=
  Finset.mem_union_right _ h

open Classical in
private theorem mem_stage_cases [Fintype M] (r : M → ℕ) (exceptionalSets : M → Finset P.L) (candidates : Finset K)
    (R : M → Finset P.L) {i : M} {u : P.L} (hu : u ∈ augmentedCandidates P r exceptionalSets candidates R i) :
    u ∈ exceptionalSets i ∨ (∃ f ∈ candidates, u = P.x (.inr i) f) ∨
      (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
  simp only [augmentedCandidates, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · exact Or.inl hu
  · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l, fun h => by subst h; exact lt_irrefl _ hl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr hu))

open Classical in
private theorem stage_family_derivative_conditions [Fintype M] (r : M → ℕ) (hr : Function.Injective r)
    (exceptionalSets : M → Finset P.L)
    (candidates : Finset K) (R : M → Finset P.L)
    (hc : ∀ i, ∀ u ∈ exceptionalSets i, u ∈ P.sub2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0)
    (h₀ : ∀ u ∈ candidates, 𝓑.D u ≠ 0)
    (hR : ∀ i, ∀ u ∈ R i, P.pd (.inr i) u ≠ 0 ∧ ∀ i', r i < r i' → P.pd (.inr i') u = 0) :
    Basic2 (P.pd ∘ Sum.inr) (augmentedCandidates P r exceptionalSets candidates R) := by
  refine ⟨r, hr, fun i u hu => ?_⟩
  simp only [Function.comp_apply]
  simp only [augmentedCandidates, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · refine ⟨(hc i u hu).2, fun i' hi' => other_pd_zero_on_single_copy P ?_ (hc i u hu).1⟩
    rintro rfl
    exact lt_irrefl _ hi'
  · refine ⟨?_, fun i' hi' => ?_⟩
    · simp only [P.pd_apply_x, ↓reduceIte]
      intro h
      exact h₀ f hf ((P.x (.inr i)).injective (h.trans (map_zero _).symm))
    · have hNonzero : (Sum.inr i' : 𝓑.Index2 ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      simp only [P.pd_apply_x, hNonzero, ↓reduceIte]
  · have hli : (Sum.inr i : 𝓑.Index2 ⊕ M) ≠ .inr l := by
      rintro ⟨⟩
      exact lt_irrefl _ hl
    refine ⟨?_, fun i' hi' => ?_⟩
    · simp [P.pd_apply_x, hli, 𝓑.hTrans4]
    · have h1 : (Sum.inr i' : 𝓑.Index2 ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      have h2 : (Sum.inr i' : 𝓑.Index2 ⊕ M) ≠ .inr l := by
        rintro ⟨⟩
        exact lt_irrefl _ (hl.trans hi')
      simp only [map_sub, P.pd_apply_x, h1, h2, ↓reduceIte, sub_zero]
  · exact hR i u hu

section Order
variable {N : Type} [Fintype N]

open Classical in
private def priorityRank (A : Set N) (x : N) : ℕ :=
  if x ∈ A then Fintype.equivFin N x else Fintype.card N + Fintype.equivFin N x

open Classical in
private theorem priority_rank_injective (A : Set N) : Function.Injective (priorityRank A) := by
  intro x y h
  have hx := (Fintype.equivFin N x).isLt
  have hy := (Fintype.equivFin N y).isLt
  apply (Fintype.equivFin N).injective
  apply Fin.ext
  unfold priorityRank at h
  split_ifs at h <;> omega

open Classical in
private theorem priority_rank_lt_of_mem_not_mem (A : Set N) {x y : N} (hx : x ∈ A) (hy : y ∉ A) :
    priorityRank A x < priorityRank A y := by
  have := (Fintype.equivFin N x).isLt
  simp only [priorityRank, hx, hy, ↓reduceIte]
  omega

open Classical in
private theorem priority_rank_lt_twice_card (A : Set N) (x : N) : priorityRank A x < 2 * Fintype.card N := by
  have := (Fintype.equivFin N x).isLt
  unfold priorityRank
  split_ifs <;> omega

end Order

end OrderedDerivativeFamilies

open Classical OrderedDerivativeFamilies in
theorem assemble_ordered_derivative_families : OrderedDerivativeFamilies := by
  intro hMapMem2 k K _ _ _ _ hK 𝓑 _ M _ _ P j o a₀ a₁ ho ha exceptionalSets candidates auxSet hc h₀ h₁
  have h₀₁ : ∀ u ∈ candidates ∪ auxSet, 𝓑.D u ≠ 0 := fun u hu => (Finset.mem_union.mp hu).elim (h₀ u) (h₁ u)
  have hgen := (hMapMem2 k K hK 𝓑 M P j).2 o ho a₀ a₁ ha
  let r : M → ℕ := priorityRank (insert o (Set.range j))
  have hr : Function.Injective r := priority_rank_injective _
  let r' : M → ℕ := fun x => 2 * Fintype.card M - r x
  have hReverseOrder : ∀ x y, r' x < r' y ↔ r y < r x := by
    intro x y
    have hx : r x < 2 * Fintype.card M := priority_rank_lt_twice_card _ x
    have hy : r y < 2 * Fintype.card M := priority_rank_lt_twice_card _ y
    simp only [r']
    omega
  have hr' : Function.Injective r' := by
    intro x y h
    apply hr
    have h1 := (hReverseOrder x y).not.mp (by omega)
    have h2 := (hReverseOrder y x).not.mp (by omega)
    omega
  let R : M → Finset P.L := fun i => if i ∈ insert o (Set.range j) then ∅ else {ratio_const_of_sq_eq P j o a₀ a₁ i}
  refine ⟨augmentedCandidates P r exceptionalSets (candidates ∪ auxSet) R, augmentedCandidates P r' exceptionalSets
      (candidates ∪ auxSet) fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine stage_family_derivative_conditions P r hr exceptionalSets _ R hc h₀₁ fun i u hu => ?_
    by_cases hi : i ∈ insert o (Set.range j)
    · simp only [R, hi, ↓reduceIte] at hu
      simp at hu
    simp only [R, hi, ↓reduceIte, Finset.mem_singleton] at hu
    subst hu
    refine ⟨fun h => (hgen i hi).1 ?_, fun i' hi' => ?_⟩
    · rw [ArithmeticResults.Curves2.normalizedFactor2, h, zero_div]
    · have hiNotMem3 : i' ∉ insert o (Set.range j) := fun h =>
        lt_asymm hi' (priority_rank_lt_of_mem_not_mem _ h hi)
      exact (hgen i hi).2 i' hiNotMem3 (by rintro rfl; exact lt_irrefl _ hi')
  · exact stage_family_derivative_conditions P r' hr' exceptionalSets _ _ hc h₀₁ fun i u hu => by simp at hu
  · exact fun i => Finset.subset_inter (base_union_image_subset_stage P r exceptionalSets _ R i)
      (base_union_image_subset_stage P r' exceptionalSets _ _ i)
  · intro i l hli
    rcases lt_or_gt_of_ne (hr.ne hli) with h | h
    · exact Finset.mem_union_left _ (earlier_parameter_diff_mem_stage P r exceptionalSets _ R h)
    · exact Finset.mem_union_right _ (earlier_parameter_diff_mem_stage P r' exceptionalSets _ _ ((hReverseOrder l i).mpr h))
  · intro i hi
    exact extra_mem_stage P r exceptionalSets _ R (by simp only [R, hi, ↓reduceIte, Finset.mem_singleton])
  · intro i u hu
    have hcases : u ∈ exceptionalSets i ∨ (∃ f ∈ candidates ∪ auxSet, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
      rcases Finset.mem_union.mp hu with hu | hu
      · exact mem_stage_cases P r exceptionalSets _ R hu
      · rcases mem_stage_cases P r' exceptionalSets _ _ hu with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · simp at h
    rcases hcases with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ?_))
      by_cases hi : i ∈ insert o (Set.range j)
      · simp only [R, hi, ↓reduceIte] at h
        simp at h
      · exact ⟨hi, by simpa only [R, hi, ↓reduceIte, Finset.mem_singleton] using h⟩

end ArithmeticResults.Curves2
