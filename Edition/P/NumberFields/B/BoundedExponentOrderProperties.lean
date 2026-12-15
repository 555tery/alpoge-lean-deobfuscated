/- Reading edition
Proves that bounded-degree exponent vectors admit an injective ranking compatible with a
swap-precedence relation, a vanishing weighted sum, a cardinality bound (r+1)^m and a
bound on single-coordinate exponents.
-/

import P.NumberFields.W.WeightedTaylorShiftStatements

namespace ArithmeticCore.NumberFields

open Finset

private lemma mem_positive_exponents_iff {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ positiveDegreeIndicesBelow r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [positiveDegreeIndicesBelow, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma apply_le_degree2 {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma mul_add_lt_of_digit_lt {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def exponentRank {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma exponentRank_lt_of_precedes {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ positiveDegreeIndicesBelow r m)
    (hν : ν ∈ positiveDegreeIndicesBelow r m) (h : RefinedMonomialOrder i₁ i₂ ν μ) : exponentRank m i₁ i₂ ν < exponentRank m i₁ i₂ μ := by
  have hμm := (mem_positive_exponents_iff.1 hμ).2
  have hNuSpec := (mem_positive_exponents_iff.1 hν).2
  have hμ₁ := apply_le_degree2 μ i₁
  have hμ₂ := apply_le_degree2 μ i₂
  have hν₁ := apply_le_degree2 ν i₁
  have hν₂ := apply_le_degree2 ν i₂
  unfold exponentRank
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact mul_add_lt_of_digit_lt (mul_add_lt_of_digit_lt (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact mul_add_lt_of_digit_lt (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def swapExponents {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma swapExponents_apply {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    swapExponents i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [swapExponents, Finsupp.equivMapDomain_apply]

private lemma degree_swapExponents {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (swapExponents i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, swapExponents_apply]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma swapExponents_involutive {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    swapExponents i₁ i₂ (swapExponents i₁ i₂ μ) = μ := by
  ext j
  simp [swapExponents_apply]

private def exponentsAtMost (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma mem_exponentsAtMost_iff {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ exponentsAtMost r k ↔ μ.degree ≤ k := by
  simp only [exponentsAtMost, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma card_exponentsAtMost_le (r k : ℕ) : (exponentsAtMost r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : exponentsAtMost r 0 ⊆ {0} := by
      intro μ hμ
      rw [mem_exponentsAtMost_iff, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : exponentsAtMost r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ exponentsAtMost r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [mem_exponentsAtMost_iff] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, mem_exponentsAtMost_iff.2 hk⟩, by simp⟩
      · have hExistsNonzeroEntry : ∃ i, μ i ≠ 0 := by
          by_contra hZeroComp
          simp only [not_exists, not_not] at hZeroComp
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => hZeroComp i] at hk
          omega
        obtain ⟨i, hi⟩ := hExistsNonzeroEntry
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have hSubAddSingle : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have hDegreeSucc : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← hSubAddSingle]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ exponentsAtMost r k := mem_exponentsAtMost_iff.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using hSubAddSingle
    calc (exponentsAtMost r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (exponentsAtMost r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma eq_single_of_degree_eq_coord {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem bounded_exponent_order_properties : monomialRankingAndCountStatement := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := positiveDegreeIndicesBelow r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have hCodeLtCard : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => exponentRank m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have hCodeEq : exponentRank m i₁ i₂ μ = exponentRank m i₁ i₂ ν := by
        rcases lt_trichotomy (exponentRank m i₁ i₂ μ) (exponentRank m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (mul_add_lt_of_digit_lt hlt (hCodeLtCard μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (mul_add_lt_of_digit_lt hgt (hCodeLtCard ν hν)))
      have hc : code μ = code ν := by
        simp only [hCodeEq] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact mul_add_lt_of_digit_lt (exponentRank_lt_of_precedes hμ hν h) (hCodeLtCard ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (swapExponents i₁ i₂) (swapExponents i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [mem_positive_exponents_iff, degree_swapExponents]
      exact mem_positive_exponents_iff.1 hμ
    · intro μ hμ
      rw [mem_positive_exponents_iff, degree_swapExponents]
      exact mem_positive_exponents_iff.1 hμ
    · intro μ _
      exact swapExponents_involutive i₁ i₂ μ
    · intro μ _
      exact swapExponents_involutive i₁ i₂ μ
    · intro μ _
      rw [degree_swapExponents, swapExponents_apply, Equiv.swap_apply_right]
  · calc (positiveDegreeIndicesBelow r m).card ≤ (exponentsAtMost r m).card := by
          refine card_le_card fun μ hμ => mem_exponentsAtMost_iff.2 ?_
          exact (mem_positive_exponents_iff.1 hμ).2.le
      _ ≤ (r + 1) ^ m := card_exponentsAtMost_le r m
  · have hsub : (positiveDegreeIndicesBelow r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨hMuMem, hDegreeSucc⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (eq_single_of_degree_eq_coord hDegreeSucc).symm⟩
      rw [mem_Ico, ← hDegreeSucc]
      exact mem_positive_exponents_iff.1 hMuMem
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem bounded_exponent_order : monomialRankingAndCountStatement := bounded_exponent_order_properties

end ArithmeticCore.NumberFields
