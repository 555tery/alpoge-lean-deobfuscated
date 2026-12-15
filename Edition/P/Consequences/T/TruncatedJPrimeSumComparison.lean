/- Reading edition
Relates vanishing orders to valuations and proves finiteness of the relevant primes to
bound two contributions by the truncated prime sum for j.
-/

module
public import P.Consequences.J.JRadicalAndExceptionalPlaceBounds
public import P.Consequences.T.TruncatedPrimeSumsAndJHeightStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_lt_one_of_order_pos2 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < projectiveVanishingOrder v x) : v.valuation F x < 1 := by
  unfold projectiveVanishingOrder at h
  by_cases hx : v.valuation F x = 0
  · rw [hx]
    exact zero_lt_one
  · have h' : WithZero.log (v.valuation F x) < 0 := by omega
    simpa using (WithZero.log_lt_iff_lt_exp hx).1 h'

private theorem one_lt_valuation_of_neg_order_pos {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < -projectiveVanishingOrder v x) : 1 < v.valuation F x := by
  unfold projectiveVanishingOrder at h
  have hx : v.valuation F x ≠ 0 := by
    intro hx
    rw [hx, WithZero.log_zero] at h
    simp at h
  have h' : (0 : ℤ) < WithZero.log (v.valuation F x) := by omega
  simpa using (WithZero.lt_log_iff_exp_lt hx).1 h'

private theorem projective_vanishing_order_inv2 (v : HeightOneSpectrum (𝓞 F)) (x : F) : projectiveVanishingOrder v x⁻¹ =
    -projectiveVanishingOrder v x := by
  unfold projectiveVanishingOrder
  rw [map_inv₀, WithZero.log_inv]

private theorem order_nat_cast_eq_zero_of_not_mem {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : projectiveVanishingOrder v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F (n : 𝓞 F)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) v).2 h
  rw [map_natCast] at h1
  unfold projectiveVanishingOrder
  rw [h1]
  simp

private theorem order_sub_1728_eq_of_neg_order_pos {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : 0 < -projectiveVanishingOrder v j) : projectiveVanishingOrder v (j - 1728) = projectiveVanishingOrder v j := by
  have hj := one_lt_valuation_of_neg_order_pos h
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    calc v.valuation F (1728 : F) = v.valuation F (algebraMap (𝓞 F) F 1728) := by
          rw [map_ofNat (algebraMap (𝓞 F) F)]
      _ ≤ 1 := HeightOneSpectrum.valuation_le_one (K := F) v (1728 : 𝓞 F)
  unfold projectiveVanishingOrder
  rw [Valuation.map_sub_eq_of_lt_left _ (h1728.trans_lt hj)]

private theorem finite_j_poles_zeros_and_1728_fibers (j : F) :
    {v : HeightOneSpectrum (𝓞 F) |
      0 < -projectiveVanishingOrder v j ∨ 0 < projectiveVanishingOrder v j ∨ 0 < projectiveVanishingOrder v (j - 1728)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) j).union
    ((HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹))).subset ?_
  rintro v (h | h | h)
  · exact Or.inl (one_lt_valuation_of_neg_order_pos h)
  · refine Or.inr (Or.inl (one_lt_valuation_of_neg_order_pos ?_))
    rw [projective_vanishing_order_inv2]
    omega
  · refine Or.inr (Or.inr (one_lt_valuation_of_neg_order_pos ?_))
    rw [projective_vanishing_order_inv2]
    omega

theorem sum_le_truncated_j_prime_sum (j : F) (p M : ℕ) :
    normalizedLogNormSum3 (exceptionalJZeroPlacesAwayFrom (6 * p) j) + normalizedLogNormSum3 (smallPolePlacesAwayFrom (6 * p) M j) ≤
      truncatedJPrimeSum M p j := by
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | projectiveVanishingOrder v (6 * p : F) = 0 ∧
      ((0 < -projectiveVanishingOrder v j ∧ -projectiveVanishingOrder v j < M) ∨ (0 < projectiveVanishingOrder v j ∧
          ¬ (3 : ℤ) ∣ projectiveVanishingOrder v j) ∨
        (0 < projectiveVanishingOrder v (j - 1728) ∧ ¬ (2 : ℤ) ∣ projectiveVanishingOrder v (j - 1728)))} with hS
  have hcast : ((6 * p : ℕ) : F) = 6 * p := by push_cast; ring
  have hfin : S.Finite := (finite_j_poles_zeros_and_1728_fibers j).subset (by
    rintro v ⟨-, (h | h | h)⟩
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1))
  have hA : exceptionalJZeroPlacesAwayFrom (6 * p) j ⊆ S := by
    rintro v ⟨hWitness, h⟩
    refine ⟨by rw [← hcast]; exact order_nat_cast_eq_zero_of_not_mem hWitness, ?_⟩
    rcases h with h | h | h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hB : smallPolePlacesAwayFrom (6 * p) M j ⊆ S := by
    rintro v ⟨hWitness, h₁, h₂⟩
    exact ⟨by rw [← hcast]; exact order_nat_cast_eq_zero_of_not_mem hWitness, Or.inl ⟨h₁, h₂⟩⟩
  have hdisj : Disjoint (exceptionalJZeroPlacesAwayFrom (6 * p) j) (smallPolePlacesAwayFrom (6 * p) M j) := by
    rw [Set.disjoint_left]
    rintro v ⟨-, h⟩ ⟨-, hUpperEstimate, -⟩
    have hsub := order_sub_1728_eq_of_neg_order_pos hUpperEstimate
    omega
  have hAB : exceptionalJZeroPlacesAwayFrom (6 * p) j ∪ smallPolePlacesAwayFrom (6 * p) M j ⊆ S := Set.union_subset hA hB
  have key : (∑ᶠ v ∈ exceptionalJZeroPlacesAwayFrom (6 * p) j, log (Ideal.absNorm v.asIdeal : ℝ)) +
      ∑ᶠ v ∈ smallPolePlacesAwayFrom (6 * p) M j, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_mem_union hdisj (hfin.subset hA) (hfin.subset hB), ← Set.union_sdiff_cancel hAB,
      finsum_mem_union Set.disjoint_sdiff_right ((hfin.subset hA).union (hfin.subset hB))
        hfin.sdiff]
    exact le_add_of_nonneg_right
      (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ Real.log_natCast_nonneg _)
  unfold normalizedLogNormSum3 truncatedJPrimeSum
  rw [← add_div]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end ArithmeticResults
