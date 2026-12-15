/- Reading edition
Extends an ordering of multiindices to replicated subsets and combines weighted
coefficient lifts with transformed Taylor identities to construct a weighted shift flag.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs
import P.NumberFields.F.FrequencyProfilesAndTaylorSubstitution

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial Finset FlattenedTaylor

variable {r k : ℕ}

private def IsProfileSubset (I : Finset (Fin (r * k))) : Prop := profileSubset (k := k) (blockMultiDegree I) = I

private instance : DecidablePred (IsProfileSubset (r := r) (k := k)) := fun _ => decEq _ _

private theorem degree_range_coord_le_of_le {m : ℕ} (hm : m ≤ k) {μ : Fin r →₀ ℕ} (h : μ ∈ positiveDegreeIndicesBelow r m)
    (i : Fin r) : μ i ≤ k :=
  ((Finsupp.le_degree i μ).trans_lt (mem_positive_degree_range.1 h).2).le.trans hm

private theorem card_profile_subset_eq_degree {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (profileSubset (k := k) μ).card = μ.degree := by
  rw [← frequency_profile_degree, frequency_profile_subset hμ]

private theorem profile_subset_is_initial_zero_set {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    IsProfileSubset (profileSubset (k := k) μ) := by
  unfold IsProfileSubset
  rw [frequency_profile_subset hμ]

private def initialZeroSetEquivDegreeRange {m : ℕ} (hm : m ≤ k) :
    {I : NonemptySmallSubsets m (r * k) // IsProfileSubset I.1} ≃ {μ // μ ∈ positiveDegreeIndicesBelow r m} where
  toFun I := ⟨blockMultiDegree I.1.1, frequency_profile_mem_degree_range I.1⟩
  invFun μ := ⟨⟨profileSubset μ.1, by
    rw [card_profile_subset_eq_degree (degree_range_coord_le_of_le hm μ.2)]
    exact mem_positive_degree_range.1 μ.2⟩, profile_subset_is_initial_zero_set (degree_range_coord_le_of_le hm μ.2)⟩
  left_inv I := Subtype.ext (Subtype.ext I.2)
  right_inv μ := Subtype.ext (frequency_profile_subset (degree_range_coord_le_of_le hm μ.2))

private def profileSubstitutionMatrix {R : Type} [CommRing R] (m : ℕ) (Φ : Fin r → MvPolynomial (Fin r) R) :
    Matrix (NonemptySmallSubsets m (r * k)) (NonemptySmallSubsets m (r * k)) R := fun I I' =>
  if IsProfileSubset I.1 then substitutionCoeff Φ (blockMultiDegree I.1) (blockMultiDegree I'.1) else if I' = I then 1 else 0

private theorem is_unit_det_profile_substitution {R : Type} [CommRing R] {m : ℕ} (hm : m ≤ k)
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : areTruncatedInverses m Φ G) :
    IsUnit (profileSubstitutionMatrix (k := k) m Φ).det := by
  have hΦ : ∀ i, constantCoeff (Φ i) = 0 := fun i => (h.1 i).1
  have hG : ∀ i, constantCoeff (G i) = 0 := fun i => (h.1 i).2
  rw [Matrix.twoBlockTriangular_det _ (fun I => IsProfileSubset I.1) (fun I hI I' hI' => by
    simp only [profileSubstitutionMatrix, ite_eq_right hI]
    rw [ite_eq_right]
    rintro rfl
    exact hI hI')]
  have hoff :
      Matrix.toSquareBlockProp (profileSubstitutionMatrix (k := k) m Φ) (fun I => ¬IsProfileSubset I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold profileSubstitutionMatrix
    rw [ite_eq_right I.2]
    by_cases hIEq3 : I = I'
    · subst hIEq3
      simp
    · rw [ite_eq_right hIEq3, ite_eq_right (fun h => hIEq3 (Subtype.ext h.symm))]
  let A : Matrix {μ // μ ∈ positiveDegreeIndicesBelow r m} {μ // μ ∈ positiveDegreeIndicesBelow r m} R := fun μ ν =>
    substitutionCoeff Φ μ.1 ν.1
  let B : Matrix {μ // μ ∈ positiveDegreeIndicesBelow r m} {μ // μ ∈ positiveDegreeIndicesBelow r m} R := fun μ ν =>
    substitutionCoeff G μ.1 ν.1
  have hSquareBlockEq : Matrix.toSquareBlockProp (profileSubstitutionMatrix (k := k) m Φ) (fun I => IsProfileSubset I.1) =
      A.submatrix (initialZeroSetEquivDegreeRange hm) (initialZeroSetEquivDegreeRange hm) := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    unfold profileSubstitutionMatrix
    rw [ite_eq_left I.2]
    rfl
  have hAB : A * B = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hT : constantCoeff (aeval G (monomial ν.1 (1 : R))) = 0 := by
      rw [constantCoeff_eq]
      exact aeval_monomial_vanishes_below hG ν.1 0 (by
        rw [map_zero]
        exact (mem_positive_degree_range.1 ν.2).1)
    have hcoeff := (h.2 (monomial ν.1 1)).1 μ.1 (mem_positive_degree_range.1 μ.2).2
    rw [coeff_aeval_sum_low_degrees hΦ hT (mem_positive_degree_range.1 μ.2).2, coeff_monomial, ← sum_coe_sort (positiveDegreeIndicesBelow r m)]
      at hcoeff
    have hsum : ∑ x, A μ x * B x ν =
        ∑ x : {x // x ∈ positiveDegreeIndicesBelow r m},
          (aeval G (monomial ν.1 (1 : R))).coeff x.1 * substitutionCoeff Φ μ.1 x.1 :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum, hcoeff]
    simp only [Subtype.ext_iff, eq_comm]
  rw [hoff, Matrix.det_one, mul_one, hSquareBlockEq, Matrix.det_submatrix_equiv_self]
  exact Matrix.isUnit_det_of_right_inverse hAB

private def profileRank {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) (I : NonemptySmallSubsets m (r * k)) : ℕ :=
  if IsProfileSubset I.1 then m * Fintype.card (NonemptySmallSubsets m (r * k)) + ρ (blockMultiDegree I.1)
  else
    (Fintype.equivFin (NonemptySmallSubsets m (r * k)) I : ℕ) + Fintype.card (NonemptySmallSubsets m (r * k)) * I.1.card

private theorem profile_rank_lt_cut_of_noninitial {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : NonemptySmallSubsets m (r * k)}
    (hI : ¬IsProfileSubset I.1) : profileRank ρ I < m * Fintype.card (NonemptySmallSubsets m (r * k)) := by
  simp only [profileRank, ite_eq_right hI]
  have h1 := (Fintype.equivFin (NonemptySmallSubsets m (r * k)) I).2
  have h2 : Fintype.card (NonemptySmallSubsets m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (NonemptySmallSubsets m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  rw [mul_comm m]
  omega

private theorem cut_le_profile_rank_of_initial {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : NonemptySmallSubsets m (r * k)}
    (hI : IsProfileSubset I.1) : m * Fintype.card (NonemptySmallSubsets m (r * k)) ≤ profileRank ρ I := by
  simp only [profileRank, ite_eq_left hI]
  omega

private theorem noninitial_rank_lt_of_card_lt {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : NonemptySmallSubsets m (r * k)} (hI : ¬IsProfileSubset I.1) (hI' : ¬IsProfileSubset I'.1)
    (h : I.1.card < I'.1.card) :
    profileRank ρ I < profileRank ρ I' := by
  simp only [profileRank, ite_eq_right hI, ite_eq_right hI']
  have h1 := (Fintype.equivFin (NonemptySmallSubsets m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (NonemptySmallSubsets m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  omega

private theorem noninitial_card_le_of_rank_lt {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : NonemptySmallSubsets m (r * k)} (hI : ¬IsProfileSubset I.1) (hI' : ¬IsProfileSubset I'.1)
    (h : profileRank ρ I < profileRank ρ I') :
    I.1.card ≤ I'.1.card :=
  not_lt.1 fun hc => absurd h (not_lt.2 (noninitial_rank_lt_of_card_lt ρ hI' hI hc).le)

private theorem profile_rank_injective {m : ℕ} {ρ : (Fin r →₀ ℕ) → ℕ}
    (hρ : Set.InjOn ρ (positiveDegreeIndicesBelow r m)) :
    Function.Injective (profileRank (k := k) (m := m) ρ) := by
  intro I I' h
  by_cases hI : IsProfileSubset I.1 <;> by_cases hI' : IsProfileSubset I'.1
  · simp only [profileRank, ite_eq_left hI, ite_eq_left hI'] at h
    have := hρ (frequency_profile_mem_degree_range I) (frequency_profile_mem_degree_range I') (by omega)
    exact Subtype.ext (hI.symm.trans ((congrArg profileSubset this).trans hI'))
  · have := profile_rank_lt_cut_of_noninitial ρ hI'
    have := cut_le_profile_rank_of_initial ρ hI
    omega
  · have := profile_rank_lt_cut_of_noninitial ρ hI
    have := cut_le_profile_rank_of_initial ρ hI'
    omega
  · rcases lt_trichotomy I.1.card I'.1.card with hc | hc | hc
    · exact absurd h (noninitial_rank_lt_of_card_lt ρ hI hI' hc).ne
    · simp only [profileRank, ite_eq_right hI, ite_eq_right hI', hc] at h
      exact (Fintype.equivFin _).injective (Fin.ext (by omega))
    · exact absurd h (noninitial_rank_lt_of_card_lt ρ hI' hI hc).ne'

private theorem monomial_profile_ite_eq (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (blockMultiDegree J) (if J = a then x else 0) = if J = a then monomial (blockMultiDegree a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def subsetDifferenceCoeffs (N : ℤ) (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then N else 0) - (if J = I₀ then N else 0)

private theorem flatten_subset_difference_eq_zero (N : ℤ) {I I₀ : Finset (Fin (r * k))}
    (h : blockMultiDegree I₀ = blockMultiDegree I) :
    flattenedPolynomial (subsetDifferenceCoeffs N I I₀) = 0 := by
  simp only [flattenedPolynomial, subsetDifferenceCoeffs, map_sub, sum_sub_distrib, monomial_profile_ite_eq, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem flattened_derivative_subset_diff {F : Type} [Field F] (s : Fin r → 𝓞 F) (N : ℤ)
    (I I₀ I' : Finset (Fin (r * k))) :
    flattenedCoeff s (subsetDifferenceCoeffs N I I₀) I' =
      N * squarefreeMonomialDerivative (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        N * squarefreeMonomialDerivative (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [flattenedCoeff, subsetDifferenceCoeffs, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem squarefree_derivative_self {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) :
    squarefreeMonomialDerivative x I I = 1 := by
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

section NumberFields4
variable {F : Type} [Field F]

private theorem initial_transformed_coeff_eq_taylor {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : value2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {I : NonemptySmallSubsets m (r * k)} (hI : IsProfileSubset I.1) :
    transformedTaylorCoeff (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (profileSubstitutionMatrix m Φ) I c =
      (aeval Φ (taylorExpansion s (flattenedPolynomial c))).coeff (blockMultiDegree I.1) := by
  rw [coeff_aeval_taylor_flattened s hΦ c hc (by rw [frequency_profile_degree]; exact I.2.2)]
  unfold transformedTaylorCoeff profileSubstitutionMatrix
  simp only [hI, ite_true]
  rfl

private theorem noninitial_coeff_eq_derivative {m : ℕ} (s : Fin r → 𝓞 F)
    (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (c : Finset (Fin (r * k)) → ℤ)
    {I : NonemptySmallSubsets m (r * k)} (hI : ¬IsProfileSubset I.1) :
    transformedTaylorCoeff (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (profileSubstitutionMatrix m Φ) I c =
      flattenedCoeff s c I.1 := by
  unfold transformedTaylorCoeff profileSubstitutionMatrix
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end NumberFields4

theorem construct_replicated_shift_flag : repeatedVariableShiftFlagStatement := by
  intro F _ _ r m k k' s ℓ H E hm hk' hℓ hH ⟨equivData⟩
  obtain ⟨G, hG⟩ := equivData.inv
  have hΦ : ∀ i, constantCoeff (equivData.Φ i) = 0 := fun i => (hG.1 i).1
  have hHNonneg : 0 ≤ H := (mul_nonneg hℓ (Nat.cast_nonneg m)).trans hH
  have hbound : ∀ I : NonemptySmallSubsets m (r * k), ∀ i, blockMultiDegree I.1 i ≤ k :=
    fun I => degree_range_coord_le_of_le hm (frequency_profile_mem_degree_range I)
  have hwt : ∀ I : NonemptySmallSubsets m (r * k), ℓ * I.1.card ≤ H := fun I =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.2.le) hℓ).trans hH
  refine ⟨{
    g := profileSubstitutionMatrix m equivData.Φ
    unit := is_unit_det_profile_substitution hm hG
    adapted := ?_
    rank := profileRank equivData.rank
    rank_inj := profile_rank_injective equivData.rank_inj
    step := fun I => if IsProfileSubset I.1 then equivData.step (blockMultiDegree I.1) else 1
    step_bound2 := ?_
    wt := fun I => if IsProfileSubset I.1 then equivData.wt (blockMultiDegree I.1) else ℓ * I.1.card
    weaken_factorial_parameter := ?_
    shift := ?_
    total := ?_ }⟩
  · intro I I' h
    unfold profileSubstitutionMatrix at h
    split_ifs at h with hI h'
    · by_contra hc
      push Not at hc
      exact h (substitution_coeff_eq_zero hΦ (by rw [frequency_profile_degree, frequency_profile_degree]; exact hc))
    · rw [h']
    · exact absurd rfl h
  · intro I
    split_ifs
    · exact equivData.step_bound2 _
    · refine ⟨one_ne_zero, ?_⟩
      have : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
      rw [this]
      exact Real.one_le_exp hHNonneg
  · intro I
    split_ifs
    · exact equivData.weaken_factorial_parameter _ (frequency_profile_mem_degree_range I)
    · rw [abs_of_nonneg (mul_nonneg hℓ (Nat.cast_nonneg _))]
      exact hwt I
  · intro I N
    by_cases hI : IsProfileSubset I.1
    · obtain ⟨P, hP, hShiftCondition, hShiftSpec, hle⟩ := equivData.shift (blockMultiDegree I.1) (frequency_profile_mem_degree_range I) N
      have hSupportExponentLe : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i =>
        (degreeOf_le_iff.1 (hle.1 i) α hα).trans hk'
      have hdiag := flatten_profile_coefficients hSupportExponentLe
      have hProfile3 : value2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (profileCoefficients P) = 0 := by
        rw [flattened_eq_aeval, hdiag]
        exact RingHom.mem_ker.1 hP
      refine ⟨profileCoefficients P, hProfile3, ?_, ?_, ?_⟩
      · rw [initial_transformed_coeff_eq_taylor s hΦ _ hProfile3 hI, hdiag, hShiftCondition]
        simp only [hI, ite_true]
      · intro I' hlt
        by_cases hI' : IsProfileSubset I'.1
        · rw [initial_transformed_coeff_eq_taylor s hΦ _ hProfile3 hI', hdiag]
          refine hShiftSpec _ (frequency_profile_mem_degree_range I') ?_
          simp only [profileRank, hI, hI', ite_true] at hlt
          omega
        · exact absurd hlt (not_lt.2 ((profile_rank_lt_cut_of_noninitial _ hI').le.trans (cut_le_profile_rank_of_initial _ hI)))
      · refine weight_bound_profile_coefficients hSupportExponentLe (by positivity) fun μ => ?_
        simp only [hI, ite_true]
        exact hle.2 μ
    · have hProfileEq : blockMultiDegree (profileSubset (k := k) (blockMultiDegree I.1)) = blockMultiDegree I.1 :=
        frequency_profile_subset (hbound I)
      have hNonzero : I.1 ≠ profileSubset (blockMultiDegree I.1) := fun h => hI h.symm
      have hcard : (profileSubset (k := k) (blockMultiDegree I.1)).card = I.1.card := by
        rw [← frequency_profile_degree, hProfileEq, frequency_profile_degree]
      have hInitialZeroSet : IsProfileSubset (profileSubset (k := k) (blockMultiDegree I.1)) := by
        unfold IsProfileSubset
        rw [hProfileEq]
      have hProfile3 : value2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (subsetDifferenceCoeffs N I.1 (profileSubset (blockMultiDegree I.1))) = 0 := by
        rw [flattened_eq_aeval, flatten_subset_difference_eq_zero N hProfileEq, map_zero]
      refine ⟨subsetDifferenceCoeffs N I.1 (profileSubset (blockMultiDegree I.1)), hProfile3, ?_, ?_, ?_⟩
      · rw [noninitial_coeff_eq_derivative s equivData.Φ _ hI, flattened_derivative_subset_diff, squarefree_derivative_self,
          squarefree_derivative_of_not_subset _ (fun hs => hNonzero (eq_of_subset_of_card_le hs hcard.le))]
        simp [hI]
      · intro I' hlt
        by_cases hI' : IsProfileSubset I'.1
        · rw [initial_transformed_coeff_eq_taylor s hΦ _ hProfile3 hI', flatten_subset_difference_eq_zero N hProfileEq]
          simp [taylorExpansion]
        · have hc := noninitial_card_le_of_rank_lt equivData.rank hI hI' hlt
          rw [noninitial_coeff_eq_derivative s equivData.Φ _ hI', flattened_derivative_subset_diff, squarefree_derivative_of_not_subset,
            squarefree_derivative_of_not_subset, mul_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ hInitialZeroSet)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        simp only [subsetDifferenceCoeffs, hI, ite_false]
        have hB : 0 ≤ |(N : ℝ)| * Real.exp (ℓ * I.1.card) := by positivity
        by_cases h1 : J = I.1
        · subst h1
          rw [ite_eq_left rfl, ite_eq_right hNonzero, sub_zero]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · by_cases h2 : J = profileSubset (blockMultiDegree I.1)
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, zero_sub, Int.cast_neg, abs_neg, hcard]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, Int.cast_zero, abs_zero, zero_mul]
            positivity
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun I : NonemptySmallSubsets m (r * k) => IsProfileSubset I.1)]
    have hoff : ∑ I : {I : NonemptySmallSubsets m (r * k) // ¬IsProfileSubset I.1},
        ((m : ℝ) - I.1.1.card) *
          ((if IsProfileSubset I.1.1 then equivData.wt (blockMultiDegree I.1.1) else ℓ * I.1.1.card) -
            ℓ * I.1.1.card) = 0 :=
      sum_eq_zero fun I _ => by simp [I.2]
    rw [hoff, add_zero, ← (initialZeroSetEquivDegreeRange hm).symm.sum_comp]
    refine le_of_eq_of_le ?_ equivData.total
    rw [← sum_coe_sort (positiveDegreeIndicesBelow r m)]
    refine sum_congr rfl fun μ _ => ?_
    have hμ := degree_range_coord_le_of_le hm μ.2
    simp [initialZeroSetEquivDegreeRange, profile_subset_is_initial_zero_set hμ, frequency_profile_subset hμ, card_profile_subset_eq_degree hμ]

theorem replicated_shift_flag_reduction : repeatedVariableShiftFlagStatement := construct_replicated_shift_flag

end ArithmeticCore.NumberFields
