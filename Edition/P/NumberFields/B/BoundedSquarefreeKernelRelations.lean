/- Reading edition
Reduces polynomials modulo squarefree multiplication relations, proves these generate the
evaluation kernel given a linear section, and bounds their degrees and weighted
coefficients.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs
import P.NumberFields.F.FractionalIdealLatticeApproximation

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ}

private def squarefreeExponent (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1

private def squarefreeMonomial (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (squarefreeExponent J) 1

private def squarefreeSum : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ squarefreeMonomial

private theorem squarefreeExponent_apply2 (J : Finset (Fin r)) (i : Fin r) :
    squarefreeExponent J i = if i ∈ J then 1 else 0 := by
  simp [squarefreeExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem squarefreeExponent_injective : Function.Injective (squarefreeExponent (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [squarefreeExponent_apply2] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all

private theorem degree_squarefreeExponent (J : Finset (Fin r)) : (squarefreeExponent J).degree = J.card := by
  simp [squarefreeExponent, map_sum, Finsupp.degree_single]

private theorem squarefreeMonomial_singleton (i : Fin r) : squarefreeMonomial {i} = X i := by
  simp [squarefreeMonomial, squarefreeExponent, X]

private theorem aeval_squarefreeMonomial (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (squarefreeMonomial J) = ∏ i ∈ J, s i := by
  rw [squarefreeMonomial, squarefreeExponent, monomial_sum_one, map_prod]
  simp [aeval_monomial]

private theorem aeval_squarefreeSum (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (squarefreeSum c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [squarefreeSum, Fintype.linearCombination_apply, map_sum, aeval_squarefreeMonomial]

private theorem value_eq_sum_smul_prod (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    value2 s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [value2, squarefreeMonomialDerivative, zsmul_eq_mul]

private theorem coeff_squarefree_polynomial (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (squarefreeSum c).coeff (squarefreeExponent J) = c J := by
  rw [squarefreeSum, Fintype.linearCombination_apply, coeff_sum]
  simp only [squarefreeMonomial, coeff_smul, coeff_monomial, smul_eq_mul, squarefreeExponent_injective.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp

private theorem coeff_squarefreeSum_eq_zero (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, squarefreeExponent J ≠ μ) : (squarefreeSum c).coeff μ = 0 := by
  rw [squarefreeSum, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [squarefreeMonomial, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]

private theorem weighted_coeff_squarefreeSum_le {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : WeightedCoefficientBound ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((squarefreeSum c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, squarefreeExponent J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [coeff_squarefree_polynomial, degree_squarefreeExponent]
    exact hc J
  · push Not at h
    simp [coeff_squarefreeSum_eq_zero c μ h, hB]

private def squarefreeProductRelation (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  squarefreeMonomial p.1 * squarefreeMonomial p.2 - squarefreeSum (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))

private theorem zsmul_mul_relation_mem_span (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • squarefreeProductRelation s σ p ∈ Ideal.span (Set.range (squarefreeProductRelation s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))

private theorem mul_relation_mem_eval_kernel [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (squarefreeSum (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    squarefreeProductRelation s σ p ∈ evaluationIdeal s := by
  rw [evaluationIdeal, RingHom.mem_ker]
  simp [squarefreeProductRelation, hσ, aeval_squarefreeMonomial]

private theorem exists_squarefree_reduction_mod_span (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - squarefreeSum c ∈ Ideal.span (Set.range (squarefreeProductRelation s σ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : squarefreeSum (r := r) (Pi.single ∅ a) = C a := by
      simp [squarefreeSum, Fintype.linearCombination_apply_single, squarefreeMonomial, squarefreeExponent,
        smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : squarefreeSum c * X i -
        squarefreeSum (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • squarefreeProductRelation s σ (J, {i}) := by
      simp only [squarefreeProductRelation, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← squarefreeMonomial_singleton, squarefreeSum, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - squarefreeSum (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - squarefreeSum c) * X i + ∑ J, c J • squarefreeProductRelation s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => zsmul_mul_relation_mem_span s σ _ _)

private theorem squarefreeSum_mem_span_of_aeval_zero (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (squarefreeSum c) = 0) :
    squarefreeSum c ∈ Ideal.span (Set.range (squarefreeProductRelation s σ)) := by
  have key : squarefreeSum c = ∑ J, c J • squarefreeProductRelation s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← aeval_squarefreeSum, hc, map_zero]
    have h1 : ∑ J, c J • squarefreeSum (σ (∏ i ∈ J, s i)) =
        squarefreeSum (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : squarefreeMonomial (r := r) ∅ = 1 := by simp [squarefreeMonomial, squarefreeExponent]
    simp only [squarefreeProductRelation, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, squarefreeSum, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => zsmul_mul_relation_mem_span s σ _ _

private theorem span_mul_relations_eq_eval_kernel [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (squarefreeSum (σ x)) = x) :
    Ideal.span (Set.range (squarefreeProductRelation s σ)) = evaluationIdeal s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact mul_relation_mem_eval_kernel s σ hσ p
  · obtain ⟨c, hc⟩ := exists_squarefree_reduction_mod_span s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (squarefreeProductRelation s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact mul_relation_mem_eval_kernel s σ hσ p) hQ
      rwa [evaluationIdeal, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [evaluationIdeal, RingHom.mem_ker] at hP
    have hAevalZero : aeval s (squarefreeSum c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (squarefreeSum_mem_span_of_aeval_zero s σ c hAevalZero)
    rwa [sub_add_cancel] at this

private theorem mul_relation_degree_weight_bound {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : WeightedCoefficientBound ℓ c B) :
    hasWeightedPolynomialBound ℓ 2 (squarefreeMonomial J * squarefreeMonomial J' - squarefreeSum c) (Real.exp (2 * ℓ * r) + B) := by
  have hMonomialMul : squarefreeMonomial J * squarefreeMonomial J' = monomial (squarefreeExponent J + squarefreeExponent J') 1 := by
    simp [squarefreeMonomial]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, hMonomialMul, coeff_monomial] at hμ
    by_cases h : squarefreeExponent J + squarefreeExponent J' = μ
    · subst h
      simp only [Finsupp.add_apply, squarefreeExponent_apply2]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, squarefreeExponent K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [squarefreeExponent_apply2]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (coeff_squarefreeSum_eq_zero c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (squarefreeExponent J + squarefreeExponent J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, degree_squarefreeExponent, degree_squarefreeExponent]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, hMonomialMul, Int.cast_sub]
    calc _ ≤ (|(((monomial (squarefreeExponent J + squarefreeExponent J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((squarefreeSum c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (weighted_coeff_squarefreeSum_le hc hB μ)

private theorem weighted_coeff_bound_sum_smul {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, WeightedCoefficientBound ℓ (L i) B) (hA : 0 ≤ A) :
    WeightedCoefficientBound ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp

private theorem house_prod_le_exp_mul_card [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) :=
          mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem fieldConstant_nonneg [NumberField F] : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem combined_error_le_pow_eight {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (hXNonneg12 : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have hDLeSq : d ≤ d ^ 2 := by nlinarith
  have hRLeSq : R ≤ R ^ 2 := by nlinarith
  have hDSNonneg : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have hSixLeE : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have hOneLeE : 1 ≤ E := by linarith
  have hESqLeEFifth : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ hOneLeE (by norm_num)
  have hEFourthLeEFifth : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ hOneLeE (by norm_num)
  have hTwoMulEFifthLeEEighth : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith

theorem bounded_kernel_relations_of_lifts : boundedKernelGeneratorsReduction := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := number_field_house_bound F
  choose L hvProp hLiftBound10 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (squarefreeSum (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (squarefreeSum (L i)) = ω i := fun i => by
      rw [aeval_squarefreeSum, ← value_eq_sum_smul_prod, hvProp]
    calc aeval s (squarefreeSum (σ x)) = ((aeval s).toLinearMap ∘ₗ squarefreeSum)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ squarefreeSum) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨squarefreeProductRelation s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact span_mul_relations_eq_eval_kernel s σ hσ
  obtain ⟨hℓ, hSizeCondition, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := integralBasisConstant F
  set R := Real.exp (logRootDiscriminant F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp fieldConstant_nonneg
  have hExpTwoLambda : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hExpEightLambda : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (logApproximationScale F) = 6 * d ^ 2 * R ^ 2 := by
      rw [logApproximationScale, Real.exp_add, Real.exp_log (by unfold idealApproximationConstant; positivity),
        idealApproximationConstant]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change hasWeightedPolynomialBound ℓ 2 (squarefreeProductRelation s σ (e.symm j)) _
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have hEllMulCardLeLambda : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((house_prod_le_exp_mul_card s hP.house_le_of_places J).trans (Real.exp_le_exp.2 (hEllMulCardLeLambda J)))
          ((house_prod_le_exp_mul_card s hP.house_le_of_places J').trans (Real.exp_le_exp.2 (hEllMulCardLeLambda J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have hSigmaExpansion : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : WeightedCoefficientBound ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [hSigmaExpansion]
    refine weighted_coeff_bound_sum_smul _ _ (fun i => hω.repr_le_house x i) (fun i K => (hLiftBound10 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [hExpTwoLambda]
    gcongr
    exact hω.house_le_of_places i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have hMonomialEstimate := mul_relation_degree_weight_bound hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change hasWeightedPolynomialBound ℓ 2 (squarefreeMonomial J * squarefreeMonomial J' - squarefreeSum (σ x)) _
  refine ⟨hMonomialEstimate.1, fun μ => (hMonomialEstimate.2 μ).trans ?_⟩
  rw [hExpEightLambda]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← hExpTwoLambda, Real.exp_le_exp]
    linarith
  have := combined_error_le_pow_eight hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this

theorem bounded_kernel_relations : boundedKernelGeneratorsReduction := bounded_kernel_relations_of_lifts

end ArithmeticCore.NumberFields
