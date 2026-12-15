/- Reading edition
Builds a determinant-one matrix grouping derivatives by frequency profile and orders
subset indices to construct a weighted shift flag on replicated variables.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications
import P.NumberFields.F.FrequencyProfilesAndPolynomialFlattening

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial Finset FlattenedTaylor

variable {r k : ℕ}

private def IsProfileSubset (I : Finset (Fin (r * k))) : Prop := profileSubset (k := k) (blockMultiDegree I) = I

private instance : DecidablePred (IsProfileSubset (r := r) (k := k)) := fun _ => decEq _ _

private theorem IsProfileSubset.eq {I I' : Finset (Fin (r * k))} (hI : IsProfileSubset I) (hI' : IsProfileSubset I')
    (h : blockMultiDegree I = blockMultiDegree I') : I = I' :=
  hI.symm.trans ((congrArg (profileSubset (k := k)) h).trans hI')

private theorem small_subset_frequency_le {m : ℕ} (hm : m ≤ k) (I : NonemptySmallSubsets m (r * k)) (i : Fin r) :
    blockMultiDegree I.1 i ≤ k := by
  have h1 := Finsupp.le_degree i (blockMultiDegree I.1)
  rw [frequency_profile_degree] at h1
  have := I.2.2
  omega

private theorem card_profile_subset_eq_degree {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (profileSubset (k := k) μ).card = μ.degree := by
  rw [← frequency_profile_degree, frequency_profile_subset hμ]

private def frequencyProfileMatrix {R : Type} [CommRing R] (m : ℕ) :
    Matrix (NonemptySmallSubsets m (r * k)) (NonemptySmallSubsets m (r * k)) R := fun I I' =>
  if IsProfileSubset I.1 then (if blockMultiDegree I'.1 = blockMultiDegree I.1 then 1 else 0) else if I' = I then 1 else 0

private theorem profile_matrix_det_eq_one {R : Type} [CommRing R] (m : ℕ) :
    (frequencyProfileMatrix (R := R) (r := r) (k := k) m).det = 1 := by
  have hz : ∀ I : NonemptySmallSubsets m (r * k), ¬IsProfileSubset I.1 → ∀ I' : NonemptySmallSubsets m (r * k), IsProfileSubset I'.1 →
      frequencyProfileMatrix (R := R) m I I' = 0 := by
    intro I hI I' hI'
    unfold frequencyProfileMatrix
    rw [if_neg hI, if_neg]
    rintro rfl
    exact hI hI'
  rw [Matrix.twoBlockTriangular_det _ (fun I => IsProfileSubset I.1) hz]
  have h1 : Matrix.toSquareBlockProp (frequencyProfileMatrix (R := R) (r := r) (k := k) m)
      (fun I => IsProfileSubset I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold frequencyProfileMatrix
    rw [if_pos I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (Subtype.ext (IsProfileSubset.eq I.2 I'.2 ht.symm)))
  have h2 : Matrix.toSquareBlockProp (frequencyProfileMatrix (R := R) (r := r) (k := k) m)
      (fun I => ¬IsProfileSubset I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold frequencyProfileMatrix
    rw [if_neg I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]
  rw [h1, h2, Matrix.det_one, Matrix.det_one, mul_one]

private def subsetRankBlock (m : ℕ) (I : NonemptySmallSubsets m (r * k)) : ℕ :=
  (if IsProfileSubset I.1 then m else 0) + I.1.card

private def subsetRank (m : ℕ) (I : NonemptySmallSubsets m (r * k)) : ℕ :=
  (Fintype.equivFin (NonemptySmallSubsets m (r * k)) I : ℕ) + Fintype.card (NonemptySmallSubsets m (r * k)) * subsetRankBlock m I

private theorem rank_lt_of_block_lt {m : ℕ} {I I' : NonemptySmallSubsets m (r * k)}
    (h : subsetRankBlock m I < subsetRankBlock m I') : subsetRank m I < subsetRank m I' := by
  have h1 := (Fintype.equivFin (NonemptySmallSubsets m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (NonemptySmallSubsets m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  unfold subsetRank
  omega

private theorem block_le_of_rank_lt {m : ℕ} {I I' : NonemptySmallSubsets m (r * k)}
    (h : subsetRank m I < subsetRank m I') : subsetRankBlock m I ≤ subsetRankBlock m I' :=
  not_lt.1 fun hc => absurd h (not_lt.2 (rank_lt_of_block_lt hc).le)

private theorem subset_rank_injective {m : ℕ} :
    Function.Injective (subsetRank (r := r) (k := k) m) := by
  have hN : ∀ I : NonemptySmallSubsets m (r * k), subsetRank m I % Fintype.card (NonemptySmallSubsets m (r * k)) =
      (Fintype.equivFin (NonemptySmallSubsets m (r * k)) I : ℕ) := fun I => by
    rw [subsetRank, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fintype.equivFin _ I).2]
  intro I I' h
  exact (Fintype.equivFin _).injective (Fin.ext (by rw [← hN, ← hN, h]))

private theorem noninitial_rank_lt_threshold {m : ℕ} {I : NonemptySmallSubsets m (r * k)} (hI : ¬IsProfileSubset I.1) :
    subsetRank m I < Fintype.card (NonemptySmallSubsets m (r * k)) * m := by
  have h1 := (Fintype.equivFin (NonemptySmallSubsets m (r * k)) I).2
  have h2 : Fintype.card (NonemptySmallSubsets m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (NonemptySmallSubsets m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  unfold subsetRank subsetRankBlock
  rw [if_neg hI, zero_add]
  omega

private theorem threshold_le_initial_rank {m : ℕ} {I : NonemptySmallSubsets m (r * k)} (hI : IsProfileSubset I.1) :
    Fintype.card (NonemptySmallSubsets m (r * k)) * m ≤ subsetRank m I := by
  have h := Nat.mul_le_mul_left (Fintype.card (NonemptySmallSubsets m (r * k))) (Nat.le_add_right m I.1.card)
  unfold subsetRank subsetRankBlock
  rw [if_pos hI]
  omega

private theorem initial_and_card_le_of_rank_lt {m : ℕ} {I I' : NonemptySmallSubsets m (r * k)} (hI : IsProfileSubset I.1)
    (h : subsetRank m I < subsetRank m I') : IsProfileSubset I'.1 ∧ I.1.card ≤ I'.1.card := by
  have hl := block_le_of_rank_lt h
  unfold subsetRankBlock at hl
  rw [if_pos hI] at hl
  by_cases hI' : IsProfileSubset I'.1
  · rw [if_pos hI'] at hl
    exact ⟨hI', by omega⟩
  · rw [if_neg hI'] at hl
    have := I'.2.2
    omega

private theorem card_le_of_rank_lt_of_noninitial {m : ℕ} {I I' : NonemptySmallSubsets m (r * k)} (hI : ¬IsProfileSubset I.1)
    (hI' : ¬IsProfileSubset I'.1) (h : subsetRank m I < subsetRank m I') : I.1.card ≤ I'.1.card := by
  have hl := block_le_of_rank_lt h
  unfold subsetRankBlock at hl
  rwa [if_neg hI, if_neg hI', zero_add, zero_add] at hl

private theorem monomial_profile_ite_eq (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (blockMultiDegree J) (if J = a then x else 0) = if J = a then monomial (blockMultiDegree a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def indicatorDifference (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then 1 else 0) - (if J = I₀ then 1 else 0)

private theorem flattened_polynomial_sub_eq_zero_of_profile_eq {I I₀ : Finset (Fin (r * k))} (h : blockMultiDegree I₀ = blockMultiDegree I) :
    flattenedPolynomial (indicatorDifference I I₀) = 0 := by
  simp only [flattenedPolynomial, indicatorDifference, map_sub, sum_sub_distrib, monomial_profile_ite_eq, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem flattened_derivative_indicator_sub {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I₀ I' : Finset (Fin (r * k))) :
    flattenedCoeff s (indicatorDifference I I₀) I' =
      squarefreeMonomialDerivative (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        squarefreeMonomialDerivative (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [flattenedCoeff, indicatorDifference, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem flattened_derivative_indicator {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I' : Finset (Fin (r * k))) :
    flattenedCoeff s (fun J => if J = I then 1 else 0) I' =
      squarefreeMonomialDerivative (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I := by
  simp [flattenedCoeff, apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem squarefree_derivative_self {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) : squarefreeMonomialDerivative x I I = 1 := by
  simp [squarefreeMonomialDerivative]

private theorem squarefree_derivative_of_not_subset {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : squarefreeMonomialDerivative x I J = 0 := by
  simp [squarefreeMonomialDerivative, h]

private def profileCoefficients (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = profileSubset α then P.coeff α else 0

private theorem flatten_profile_coefficients {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    flattenedPolynomial (profileCoefficients (k := k) P) = P := by
  simp only [flattenedPolynomial, profileCoefficients, map_sum, monomial_profile_ite_eq]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [frequency_profile_subset (hP α hα)]

private theorem weight_bound_profile_coefficients {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) :
    WeightedCoefficientBound ℓ (profileCoefficients (k := k) P) B := by
  intro J
  by_cases h : ∃ α ∈ P.support, J = profileSubset α
  · obtain ⟨α, hα, rfl⟩ := h
    have hProfile3 : profileCoefficients (k := k) P (profileSubset α) = P.coeff α := by
      rw [profileCoefficients, sum_eq_single α]
      · simp
      · intro β hβ hNonzero
        rw [ite_eq_right]
        intro heq
        apply hNonzero
        rw [← frequency_profile_subset (k := k) (hP β hβ), ← heq, frequency_profile_subset (hP α hα)]
      · intro hα'
        exact absurd hα hα'
    rw [hProfile3, card_profile_subset_eq_degree (hP α hα)]
    exact hle α
  · have hProfile3 : profileCoefficients (k := k) P J = 0 :=
      sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [hProfile3, Int.cast_zero, abs_zero, zero_mul]
    exact hB

private theorem constant_coeff_subst_taylor_hom2 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (P : MvPolynomial (Fin r) ℤ) : constantCoeff (taylorExpansion s P) = aeval s P := by
  unfold taylorExpansion
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

section NumberFields4
variable {F : Type} [Field F]

private theorem initial_coeff_eq_profile_sum {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : NonemptySmallSubsets m (r * k)} (hI : IsProfileSubset I.1) :
    transformedTaylorCoeff (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (frequencyProfileMatrix m) I c =
      ∑ I' : NonemptySmallSubsets m (r * k), if blockMultiDegree I'.1 = blockMultiDegree I.1 then flattenedCoeff s c I'.1 else 0 := by
  unfold transformedTaylorCoeff frequencyProfileMatrix
  simp only [hI, ite_true, ite_mul, one_mul, zero_mul]
  rfl

private theorem transformed_coeff_of_initial_zero_set {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : NonemptySmallSubsets m (r * k)} (hI : IsProfileSubset I.1) :
    transformedTaylorCoeff (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (frequencyProfileMatrix m) I c =
      (taylorExpansion s (flattenedPolynomial c)).coeff (blockMultiDegree I.1) := by
  rw [initial_coeff_eq_profile_sum s c hI, taylor_flattened_polynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I' : Finset (Fin (r * k)) => 1 ≤ I'.card ∧ I'.card < m)]
  have hz : ∑ I' : {I' : Finset (Fin (r * k)) // ¬(1 ≤ I'.card ∧ I'.card < m)},
      (if blockMultiDegree I'.1 = blockMultiDegree I.1 then flattenedCoeff s c I'.1 else 0) = 0 := by
    refine sum_eq_zero fun I' _ => if_neg fun h => I'.2 ?_
    have h1 := frequency_profile_degree (k := k) I'.1
    rw [h, frequency_profile_degree] at h1
    rw [← h1]
    exact I.2
  rw [hz, add_zero]

private theorem transformed_coeff_of_not_initial_zero_set {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : NonemptySmallSubsets m (r * k)} (hI : ¬IsProfileSubset I.1) :
    transformedTaylorCoeff (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (frequencyProfileMatrix m) I c =
      flattenedCoeff s c I.1 := by
  unfold transformedTaylorCoeff frequencyProfileMatrix
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

private theorem initial_indicator_coeff_eq_delta {m : ℕ} (s : Fin r → 𝓞 F) {I I' : NonemptySmallSubsets m (r * k)}
    (hI : IsProfileSubset I.1) (hI' : IsProfileSubset I'.1) (hc : I.1.card ≤ I'.1.card) :
    transformedTaylorCoeff (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (frequencyProfileMatrix m) I'
      (fun J => if J = I.1 then 1 else 0) = if I' = I then 1 else 0 := by
  rw [initial_coeff_eq_profile_sum s _ hI', sum_eq_single I]
  · simp only [flattened_derivative_indicator, squarefree_derivative_self]
    by_cases h : I' = I
    · rw [if_pos h, if_pos (congrArg (fun I : NonemptySmallSubsets m (r * k) => blockMultiDegree I.1) h).symm]
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (IsProfileSubset.eq hI' hI ht.symm))
  · intro b _ hb
    by_cases ht : blockMultiDegree b.1 = blockMultiDegree I'.1
    swap
    · rw [if_neg ht]
    rw [if_pos ht, flattened_derivative_indicator, squarefree_derivative_of_not_subset]
    intro hs
    have h1 := frequency_profile_degree (k := k) b.1
    rw [ht, frequency_profile_degree] at h1
    exact hb (Subtype.ext (eq_of_subset_of_card_le hs (hc.trans h1.le)))
  · intro h
    exact absurd (mem_univ I) h

end NumberFields4

theorem construct_replicated_shift_flag : WeightedPresentationOfTaylorLifts := by
  intro F _ _ r m k s ℓ H T hm hAuxBound6 hFlat3
  refine ⟨{
    g := frequencyProfileMatrix m
    unit := by rw [profile_matrix_det_eq_one]; exact isUnit_one
    adapted := ?_
    rank := subsetRank m
    rank_inj := subset_rank_injective
    cut := Fintype.card (NonemptySmallSubsets m (r * k)) * m
    shift := ?_
    flat := ?_ }⟩
  · intro I I' h
    unfold frequencyProfileMatrix at h
    by_cases hI : IsProfileSubset I.1
    · rw [if_pos hI] at h
      by_cases ht : blockMultiDegree I'.1 = blockMultiDegree I.1
      · rw [← frequency_profile_degree (k := k) I'.1, ht, frequency_profile_degree]
      · exact absurd (if_neg ht) h
    · rw [if_neg hI] at h
      by_cases he : I' = I
      · rw [he]
      · exact absurd (if_neg he) h
  · intro I
    by_cases hI : IsProfileSubset I.1
    · refine ⟨fun J => if J = I.1 then 1 else 0,
        fun h => absurd h (not_lt.2 (threshold_le_initial_rank hI)), ?_, ?_, ?_⟩
      · rw [initial_indicator_coeff_eq_delta s hI hI le_rfl, if_pos rfl]
      · intro I' hlt
        obtain ⟨hI', hc⟩ := initial_and_card_le_of_rank_lt hI hlt
        rw [initial_indicator_coeff_eq_delta s hI hI' hc, if_neg]
        rintro rfl
        exact lt_irrefl _ hlt
      · intro J
        dsimp only
        by_cases hIndexJ : J = I.1
        · rw [if_pos hIndexJ, if_pos (congrArg Finset.card hIndexJ)]
          simp
        · rw [if_neg hIndexJ, abs_zero]
          split_ifs <;> norm_num
    · have hProfileEq : blockMultiDegree (profileSubset (k := k) (blockMultiDegree I.1)) = blockMultiDegree I.1 :=
        frequency_profile_subset (small_subset_frequency_le hAuxBound6 I)
      have hNonzero : I.1 ≠ profileSubset (blockMultiDegree I.1) := fun h => hI h.symm
      have hcard : (profileSubset (k := k) (blockMultiDegree I.1)).card = I.1.card := by
        rw [← frequency_profile_degree, hProfileEq, frequency_profile_degree]
      have hInitialZeroSet : IsProfileSubset (profileSubset (k := k) (blockMultiDegree I.1)) := by
        unfold IsProfileSubset
        rw [hProfileEq]
      have hProfile3 : value2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (indicatorDifference I.1 (profileSubset (blockMultiDegree I.1))) = 0 := by
        rw [flattened_eq_aeval, flattened_polynomial_sub_eq_zero_of_profile_eq hProfileEq, map_zero]
      refine ⟨indicatorDifference I.1 (profileSubset (blockMultiDegree I.1)), fun _ => hProfile3, ?_, ?_, ?_⟩
      · rw [transformed_coeff_of_not_initial_zero_set s _ hI, flattened_derivative_indicator_sub, squarefree_derivative_self,
          squarefree_derivative_of_not_subset _ (fun hs => hNonzero (eq_of_subset_of_card_le hs hcard.le)), sub_zero]
      · intro I' hlt
        by_cases hI' : IsProfileSubset I'.1
        · rw [transformed_coeff_of_initial_zero_set s _ hI', flattened_polynomial_sub_eq_zero_of_profile_eq hProfileEq]
          simp [taylorExpansion]
        · have hc := card_le_of_rank_lt_of_noninitial hI hI' hlt
          rw [transformed_coeff_of_not_initial_zero_set s _ hI', flattened_derivative_indicator_sub, squarefree_derivative_of_not_subset,
            squarefree_derivative_of_not_subset, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ hInitialZeroSet)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        by_cases h1 : J = I.1
        · subst h1
          rw [indicatorDifference, if_pos rfl, if_neg hNonzero, if_pos rfl]
          norm_num
        · by_cases h2 : J = profileSubset (blockMultiDegree I.1)
          · subst h2
            rw [indicatorDifference, if_neg h1, if_pos rfl, if_pos hcard]
            norm_num
          · rw [indicatorDifference, if_neg h1, if_neg h2, sub_self, abs_zero]
            split_ifs <;> norm_num
  · intro x hx
    obtain ⟨P, hP, hle⟩ := hFlat3 x hx
    have hPBound4 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i => degreeOf_le_iff.1 (hle.1 i) α hα
    have hdiag := flatten_profile_coefficients hPBound4
    have hB : 0 ≤ Real.exp T * house (x : F) + Real.exp H :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le (house_nonneg _)) (Real.exp_pos _).le
    refine ⟨profileCoefficients P, ?_, ?_, weight_bound_profile_coefficients hPBound4 hB hle.2⟩
    · rw [flattened_eq_aeval, hdiag, ← constant_coeff_subst_taylor_hom2, constantCoeff_eq,
        hP 0 (by rw [(Finsupp.degree_eq_zero_iff 0).2 rfl]; exact hm), coeff_zero_C]
    · intro I hEstimate
      have hI : IsProfileSubset I.1 := by
        by_contra h
        exact absurd hEstimate (not_le.2 (noninitial_rank_lt_threshold h))
      rw [transformed_coeff_of_initial_zero_set s _ hI, hdiag, hP _ (by rw [frequency_profile_degree]; exact I.2.2), coeff_C, if_neg]
      intro h
      have h2 := frequency_profile_degree (k := k) I.1
      rw [← h, (Finsupp.degree_eq_zero_iff 0).2 rfl] at h2
      have := I.2.1
      omega

theorem replicated_shift_flag_reduction : WeightedPresentationOfTaylorLifts := construct_replicated_shift_flag

end ArithmeticCore.NumberFields
