/- Reading edition
Combines the primitive count asymptotic, volume facts, finiteness and a large-coefficient
tail bound to derive an asymptotic for primitive curves counted without the auxiliary
height restriction.
-/

module
public import P.Consequences.D.DiscriminantLatticeCountReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

private lemma finite_of_finset_card_le {α : Type*} {s : Set α} (B : ℝ)
    (h : ∀ t : Finset α, (t : Set α) ⊆ s → (t.card : ℝ) ≤ B) : s.Finite := by
  by_contra hs
  obtain ⟨t, htSpec, htc⟩ := Set.Infinite.exists_subset_card_eq hs (⌈B⌉₊ + 1)
  have hB := h t htSpec
  rw [htc] at hB
  push_cast at hB
  linarith [Nat.le_ceil B]

theorem asymptotic_count_assembly : FullDiscriminantCountReduction := by
  intro C hWeight3 hCases4 truncatedSupportFiber hCut σ hσ n X hX
  set P : Set (ℤ × ℤ) := {q | IsMinimalPair q.1 q.2 ∧ 0 < σ * discriminantForm q.1 q.2 ∧
    ((σ * discriminantForm q.1 q.2 : ℤ) : ℝ) ≤ X}
  set T₁ : Set (ℤ × ℤ) := {q | q ∈ truncatedDiscriminantLattice σ X (X ^ 2) ∧ IsMinimalPair q.1 q.2}
  set T₂ : Set (ℤ × ℤ) := {q | q ∈ P ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)}
  have hT₁ : T₁.Finite := (truncatedSupportFiber σ X (X ^ 2)).subset fun q hq => hq.1
  have hbound : ∀ t : Finset (ℤ × ℤ), (t : Set (ℤ × ℤ)) ⊆ T₂ →
      (t.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := fun t ht =>
    hCut σ hσ n X hX t fun q hq => ⟨(ht hq).1.1, (ht hq).1.2.1, (ht hq).1.2.2, (ht hq).2⟩
  have hT₂ : T₂.Finite := finite_of_finset_card_le _ hbound
  have hsplit : P = T₁ ∪ T₂ := by
    ext q
    simp only [P, T₁, T₂, truncatedDiscriminantLattice, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hReductionBound, hpos, hle⟩
      rcases le_or_gt ((|q.1| ^ 3 : ℤ) : ℝ) (X ^ 2) with h | h
      · exact Or.inl ⟨⟨hpos, hle, h⟩, hReductionBound⟩
      · exact Or.inr ⟨⟨hReductionBound, hpos, hle⟩, h⟩
    · rintro (⟨⟨hpos, hle, -⟩, hReductionBound⟩ | ⟨hP, -⟩)
      · exact ⟨hReductionBound, hpos, hle⟩
      · exact hP
  have hdisj : Disjoint T₁ T₂ :=
    Set.disjoint_left.mpr fun q h₁ h₂ => (not_lt.mpr h₁.1.2.2) h₂.2
  have hP : P.Finite := hsplit ▸ hT₁.union hT₂
  refine ⟨hP.toFinset, fun q => hP.mem_toFinset, ?_⟩
  have hcard : (hP.toFinset.card : ℝ) = T₁.ncard + T₂.ncard := by
    rw [← Set.ncard_eq_toFinset_card P hP, hsplit, Set.ncard_union_eq hdisj hT₁ hT₂]
    push_cast
    rfl
  have hCardT2_2 : (T₂.ncard : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
    rw [Set.ncard_eq_toFinset_card T₂ hT₂]
    exact hbound _ (by simp)
  have hc : unitDiscriminantVolume σ ≤ 1 := (hCases4 σ hσ).2.2.1
  have hPowBound8 : X ^ ((2 : ℝ) / 3) ≤ X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right (by positivity))
  have hPowNonnegPrime : 0 ≤ X ^ ((2 : ℝ) / 3) := by positivity
  have hreg := hWeight3 σ hσ X hX
  rw [hcard, discriminantErrorConstant]
  push_cast
  calc |(T₁.ncard : ℝ) + T₂.ncard - unitDiscriminantVolume σ / zetaTen * X ^ ((5 : ℝ) / 6)|
      ≤ |(T₁.ncard : ℝ) - unitDiscriminantVolume σ / zetaTen * X ^ ((5 : ℝ) / 6)| + T₂.ncard := by
        rw [add_sub_right_comm]
        refine (abs_add_le _ _).trans ?_
        rw [Nat.abs_cast]
    _ ≤ (512 * unitDiscriminantVolume σ + 20) * X ^ ((2 : ℝ) / 3) +
        C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := add_le_add hreg hCardT2_2
    _ ≤ (1044 + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
        nlinarith

end ArithmeticResults.DiscriminantCounting
