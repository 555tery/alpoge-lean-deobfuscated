/- Reading edition
Uses a degree-weighted sum of coefficient houses to bound Taylor substitutions and
polynomial products, and realizes bounded squarefree coefficients by multilinear integer
polynomials.
-/

import P.NumberFields.T.TraceDualApproximationAndTaylorLifting

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma house_zero4 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

private lemma house_one3 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private def weightedNorm (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)

private lemma weightedNorm_eq_sum_of_support_subset (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    weightedNorm ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [house_zero4]

private lemma weighted_norm_nonneg (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ weightedNorm ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private lemma weighted_coeff_le_weightedNorm (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ weightedNorm ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [house_zero4] using weighted_norm_nonneg ℓ η

private lemma weightedNorm_zero (ℓ : ℝ) : weightedNorm ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [weightedNorm]

private lemma weighted_norm_add_le (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    weightedNorm ℓ (p + q) ≤ weightedNorm ℓ p + weightedNorm ℓ q := by
  classical
  rw [weightedNorm_eq_sum_of_support_subset ℓ (S := p.support ∪ q.support) support_add,
    weightedNorm_eq_sum_of_support_subset ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    weightedNorm_eq_sum_of_support_subset ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _

private lemma weighted_norm_sum_le (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    weightedNorm ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weightedNorm ℓ (f i) :=
  Finset.le_sum_of_subadditive (weightedNorm ℓ) (weightedNorm_zero ℓ).le (weighted_norm_add_le ℓ) s f

private lemma weightedNorm_monomial_le (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    weightedNorm ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [weightedNorm_eq_sum_of_support_subset ℓ support_monomial_subset]
  simp

private lemma weighted_norm_mul_le (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    weightedNorm ℓ (p * q) ≤ weightedNorm ℓ p * weightedNorm ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (weighted_norm_sum_le ℓ _ _).trans ?_
  rw [weightedNorm, weightedNorm, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (weighted_norm_sum_le ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (weightedNorm_monomial_le ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring

private lemma weighted_norm_one (ℓ : ℝ) : weightedNorm ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, weightedNorm_eq_sum_of_support_subset ℓ support_monomial_subset]
  simp [house_one3]

private lemma weightedNorm_prod_le (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    weightedNorm ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, weightedNorm ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weighted_norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (weighted_norm_mul_le ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (weighted_norm_nonneg ℓ _))

private lemma weighted_norm_pow_le (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    weightedNorm ℓ (p ^ n) ≤ weightedNorm ℓ p ^ n := by
  induction n with
  | zero => simp [weighted_norm_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (weighted_norm_mul_le ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (weighted_norm_nonneg ℓ _))

private lemma weightedNorm_C_le (ℓ : ℝ) (a : 𝓞 F) :
    weightedNorm ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (weightedNorm_monomial_le ℓ _ _).trans ?_
  simp

private lemma weightedNorm_X_le (ℓ : ℝ) (i : Fin r) :
    weightedNorm ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (weightedNorm_monomial_le ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [house_one3]

private lemma exponent_le_of_mem_support5 {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)

private lemma degree_le_mul_of_mem_support {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => exponent_le_of_mem_support5 h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma card_support_le_of_degree_of_le2 {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (exponent_le_of_mem_support5 h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp

private lemma add_one_pow_le_exp_mul (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private lemma weightedNorm_substTaylor_le {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    weightedNorm ℓ (taylorExpansion s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have hShiftVarBound : ∀ i, weightedNorm ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := weightedNorm_C_le (r := r) ℓ (s i)
    have h2 := weightedNorm_X_le (F := F) ℓ i
    linarith [weighted_norm_add_le ℓ (C (s i)) (X i), hs i]
  rw [taylorExpansion, aeval_def, eval₂_eq']
  refine (weighted_norm_sum_le ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (weighted_norm_mul_le ℓ _ _).trans ?_
  have hconst : weightedNorm ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (weightedNorm_C_le ℓ _).trans ?_
    simp
  have hShiftProductBound : weightedNorm ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (weightedNorm_prod_le ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => weighted_norm_nonneg ℓ _)
      (fun i _ => (weighted_norm_pow_le ℓ _ _).trans
        (pow_le_pow_left₀ (weighted_norm_nonneg ℓ _) (hShiftVarBound i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst hShiftProductBound (weighted_norm_nonneg ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring

private lemma substTaylor_weighted_coeff_bound {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : hasWeightedPolynomialBound ℓ k P B) : hasWeightedJetBound ℓ m (taylorExpansion s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨hDegree20, hBound58⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hBound58 0)
  intro ν _
  refine (weighted_coeff_le_weightedNorm ℓ _ ν).trans ((weightedNorm_substTaylor_le hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast card_support_le_of_degree_of_le2 hDegree20
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := two_pow_le_exp (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (hBound58 μ) (pow_le_pow_right₀ one_le_two (degree_le_mul_of_mem_support hDegree20 hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact add_one_pow_le_exp_mul k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring

open Finset.HasAntidiagonal in
private lemma weighted_polynomial_bound_mul2 {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : hasWeightedPolynomialBound ℓ k P B) (hP' : hasWeightedPolynomialBound ℓ k' P' B') :
    hasWeightedPolynomialBound ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨hDegree20, hBound58⟩ := hP
  obtain ⟨hPPrimeFirst, hPPrimeSecond⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hBound58 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hPPrimeSecond 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (hDegree20 i) (hPPrimeFirst i)), fun ν => ?_⟩
  have hAntidiagonalTermBound : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (hBound58 _) (hPPrimeSecond _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤
      P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have hFilteredCardBound : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (card_support_le_of_degree_of_le2 hDegree20)
  rw [coeff_mul]
  push_cast
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum hAntidiagonalTermBound
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact add_one_pow_le_exp_mul k r

private def squarefreeExponent2 (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private lemma squarefreeExponent_apply (J : Finset (Fin r)) (i : Fin r) :
    squarefreeExponent2 J i = if i ∈ J then 1 else 0 := by
  simp [squarefreeExponent2]

private lemma squarefreeExponent_injective2 :
    Function.Injective (squarefreeExponent2 (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [squarefreeExponent_apply] at this
  split_ifs at this <;> simp_all

private lemma squarefreeExponent_degree (J : Finset (Fin r)) :
    (squarefreeExponent2 J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [squarefreeExponent_apply]

omit [NumberField F] in
private lemma aeval_squarefree_monomial (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (squarefreeExponent2 J) a) = (a : 𝓞 F) * squarefreeMonomialDerivative s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [squarefreeMonomialDerivative, squarefreeExponent_apply, pow_ite, Finset.prod_ite_mem]

private lemma coeff_squarefree_sum_eq_or_zero (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, squarefreeExponent2 J = μ ∧
        (∑ J', monomial (squarefreeExponent2 J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (squarefreeExponent2 J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, squarefreeExponent2 J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [squarefreeExponent_injective2.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show squarefreeExponent2 J ≠ μ from fun h' => h ⟨J, h'⟩]

omit [NumberField F] in
private lemma exists_bounded_multilinear_poly (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : WeightedCoefficientBound ℓ c B) : ∃ P, hasWeightedPolynomialBound ℓ 1 P B ∧ aeval s P = value2 s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (squarefreeExponent2 J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases coeff_squarefree_sum_eq_or_zero c μ with ⟨J, rfl, -⟩ | h
    · rw [squarefreeExponent_apply]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases coeff_squarefree_sum_eq_or_zero c μ with ⟨J, rfl, h⟩ | h
    · rw [h, squarefreeExponent_degree]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, value2]
    exact Finset.sum_congr rfl fun J _ => aeval_squarefree_monomial s J (c J)

theorem weighted_estimates_from_norm : weightedPolynomialEstimates := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => substTaylor_weighted_coeff_bound hs hP, fun P P' hP hP' => weighted_polynomial_bound_mul2 hP hP',
    fun c hc => exists_bounded_multilinear_poly s hc⟩

theorem weighted_polynomial_estimates : weightedPolynomialEstimates := weighted_estimates_from_norm

end ArithmeticCore.NumberFields
