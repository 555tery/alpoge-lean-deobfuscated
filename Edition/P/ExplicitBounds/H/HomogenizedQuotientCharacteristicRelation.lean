/- Reading edition
Divides characteristic polynomial coefficients by prescribed powers of Δ and homogenizes
them to obtain a bounded polynomial relation for values of A divided by Δⁿ.
-/

import P.ExplicitBounds.B.BivariateHouseNorm
import P.ExplicitBounds.M.MultiplicationCharacteristicPolynomial
import P.ExplicitBounds.W.WeightedRemainderAndCharpolyDegrees
import P.ExplicitBounds.M.MultiplicationCharpolyHouseBounds
import P.ExplicitBounds.C.CharpolyCoefficientDivisibility
import P.ExplicitBounds.H.HeightOfPolynomialQuotientCoefficients
import P.ExplicitBounds.B.BinaryPolynomialHomogenization
import P.ExplicitBounds.R.RootHeightFromIntegralHouseBounds

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

variable {K : Type} [Field K] [NumberField K]

private def quotientCharpolyCoeff {δ : ℕ} {Λ : ℝ} (M : BoundedMonicModel K δ Λ) (A : (𝓞 K)[X][X]) (n j : ℕ) : K[X] :=
  ((mulCharpoly M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K) /
    M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j))

private def homogenizedQuotientCharpoly {δ : ℕ} {Λ : ℝ} (M : BoundedMonicModel K δ Λ) (A : (𝓞 K)[X][X]) (m n :
    ℕ) : (BinaryPolynomial K)[X] :=
  ∑ j ∈ Finset.range (M.g.natDegree + 1),
    monomial j (homogenizeToDegree4 (2 * δ * m * (M.g.natDegree - j)) (quotientCharpolyCoeff M A n j))

section ImportedModelBounds
variable {δ m n : ℕ} {Λ L : ℝ} (M : BoundedMonicModel K δ Λ) (A : (𝓞 K)[X][X])

private theorem coeff_homogenized_quotient_charpoly (i : ℕ) :
    (homogenizedQuotientCharpoly M A m n).coeff i = if i ≤ M.g.natDegree then
      homogenizeToDegree4 (2 * δ * m * (M.g.natDegree - i)) (quotientCharpolyCoeff M A n i) else 0 := by
  simp [homogenizedQuotientCharpoly, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

private theorem quotient_charpoly_top_coeff : quotientCharpolyCoeff M A n M.g.natDegree = 1 := by
  have h := (mul_charpoly_monic M.g A M.monic).coeff_natDegree
  rw [mul_charpoly_natDegree] at h
  simp [quotientCharpolyCoeff, h]

private theorem quotient_charpoly_coeff_degree_le (hA : HasBivariateSizeBound A m L) (j : ℕ) :
    (quotientCharpolyCoeff M A n j).natDegree ≤ (m + δ * m) * (M.g.natDegree - j) :=
  (natDegree_le_natDegree (degree_div_le _ _)).trans (natDegree_map_le.trans
    (mul_charpoly_coeff_degree_le M.g A M.monic δ m M.weight hA.1 (fun i => (hA.2 i).1) j))

private theorem weighted_degree_le_uniform_bound (j : ℕ) : (m + δ * m) * (M.g.natDegree - j) ≤ m * δ * (δ + 1) := by
  calc (m + δ * m) * (M.g.natDegree - j) ≤ (m + δ * m) * δ := by
        have := M.degree
        exact Nat.mul_le_mul_left _ (by omega)
    _ = m * δ * (δ + 1) := by ring

private theorem homogenized_charpoly_coord_dual (hA : HasBivariateSizeBound A m L) :
    WeightedMonicForm (2 * δ * m) M.g.natDegree (homogenizedQuotientCharpoly M A m n) := by
  have hCoeffOne : (homogenizedQuotientCharpoly M A m n).coeff M.g.natDegree = 1 := by
    have h1 : (1 : K[X]).support = {0} := by simpa using support_C (one_ne_zero : (1 : K) ≠ 0)
    simp [coeff_homogenized_quotient_charpoly, quotient_charpoly_top_coeff, homogenizeToDegree4, h1]
  have hle : (homogenizedQuotientCharpoly M A m n).natDegree ≤ M.g.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [coeff_homogenized_quotient_charpoly, not_le.mpr hi]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hCoeffOne,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hCoeffOne]; exact one_ne_zero), fun i hi => ?_⟩
  simp only [coeff_homogenized_quotient_charpoly, hi, ↓reduceIte]
  refine homogenize_is_homogeneous2 ((quotient_charpoly_coeff_degree_le M A hA i).trans ?_)
  rcases Nat.eq_zero_or_pos (M.g.natDegree - i) with h | h
  · simp [h]
  · have h1 : 1 ≤ δ := by have := M.degree; omega
    calc (m + δ * m) * (M.g.natDegree - i) ≤ (δ * m + δ * m) * (M.g.natDegree - i) := by
          gcongr; nlinarith
      _ = 2 * δ * m * (M.g.natDegree - i) := by ring

private theorem eval_homogenized_charpoly_eq_zero {F : Type} [Field F] (φ : K →+* F) (t y : F)
    (hy : evalBivariate φ t y M.g = 0)
    (hd : evalBivariate φ t y (.C M.Δ) ≠ 0)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((mulCharpoly M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    (homogenizedQuotientCharpoly M A m n).eval₂ (MvPolynomial.eval₂Hom φ ![1, t])
      (evalBivariate φ t y A / evalBivariate φ t y (.C M.Δ) ^ n) = 0 := by
  have hΔ : M.Δ.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero
  have hEvalC : evalBivariate φ t y (.C M.Δ) = (M.Δ.map (algebraMap (𝓞 K) K)).eval₂ φ t := by
    simp [evalBivariate, eval₂_map]
  have hc : ∀ j, ((mulCharpoly M.g A M.monic).coeff j).eval₂ (φ.comp (algebraMap (𝓞 K) K)) t =
      evalBivariate φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (quotientCharpolyCoeff M A n j).eval₂ φ t := by
    intro j
    rw [← eval₂_map, ← EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hΔ) (hdvd j), eval₂_mul,
        eval₂_pow,
      ← hEvalC]
    rfl
  have hch := mul_charpoly_eval_eq_zero M.g A M.monic (φ.comp (algebraMap (𝓞 K) K)) t y hy
  rw [eval₂_eq_sum_range, mul_charpoly_natDegree] at hch
  simp only [coe_eval₂RingHom, hc] at hch
  rw [homogenizedQuotientCharpoly, eval₂_finsetSum]
  simp only [eval₂_monomial, eval_homogenize_on_one]
  rw [← mul_right_inj' (pow_ne_zero (n * M.g.natDegree) hd), mul_zero, Finset.mul_sum, ← hch]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjLe : j ≤ M.g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : evalBivariate φ t y (.C M.Δ) ^ (n * M.g.natDegree) =
      evalBivariate φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (evalBivariate φ t y (.C M.Δ) ^ n) ^ j := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hjLe]
  rw [hsplit, div_pow]
  field_simp
  rfl

private theorem charpoly_cost_le_fourteenth_power {m δ S : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hS : 1 ≤ S) :
    (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1))) ≤
      (m + δ + 2) ^ 14 * S := by
  obtain ⟨X, hX⟩ : ∃ X, X = m + δ + 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = m * δ * (δ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * δ + 1 := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by rw [hX]; linarith
  have hP1 : 1 ≤ P := by
    rw [hP]; have := mul_nonneg (mul_nonneg hm hδ) (by linarith : (0 : ℝ) ≤ δ + 1); linarith
  have hOneLeQ : 1 ≤ Q := by rw [hQ]; have := mul_nonneg hm hδ; linarith
  have h1 : 2 * P ≤ X ^ 3 := by
    have e : X ^ 3 - 2 * P = m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ +
        6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by rw [hX, hP]; ring
    have : 0 ≤ m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ + 6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by positivity
    linarith
  have h2 : 2 * Q ≤ X ^ 2 := by
    have e : X ^ 2 - 2 * Q = m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by rw [hX, hQ]; ring
    have : 0 ≤ m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by positivity
    linarith
  have h3 : 2 * δ ^ 3 + 1 ≤ 2 * X ^ 3 := by
    have e : 2 * X ^ 3 - (2 * δ ^ 3 + 1) = 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 +
        24 * m * δ + 12 * δ ^ 2 + 24 * m + 24 * δ + 15 := by rw [hX]; ring
    have : 0 ≤ 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 + 24 * m * δ + 12 * δ ^ 2 +
        24 * m +
        24 * δ + 15 := by positivity
    linarith
  have hDeltaLeX : δ + 1 ≤ X := by rw [hX]; linarith
  have hX3Nonneg : 0 ≤ X ^ 3 := by positivity
  have hFourLeX2 : 4 ≤ X ^ 2 := by nlinarith
  have hFourX3Le : 4 * X ^ 3 ≤ X ^ 5 := by
    calc 4 * X ^ 3 ≤ X ^ 2 * X ^ 3 := by gcongr
      _ = X ^ 5 := by ring
  have hFourX5Le : 4 * X ^ 5 ≤ X ^ 7 := by
    calc 4 * X ^ 5 ≤ X ^ 2 * X ^ 5 := by gcongr
      _ = X ^ 7 := by ring
  have hP2 : 4 * P ^ 2 ≤ X ^ 6 := by nlinarith
  have hU : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 ≤ X ^ 7 * S := by
    have a : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) ≤ Q * (X ^ 5 * S + 2 * X ^ 3) := by gcongr
    have b : 2 * (Q * (X ^ 5 * S + 2 * X ^ 3)) ≤ X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) := by
      rw [← mul_assoc]; gcongr
    have c : X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) = X ^ 7 * S + 2 * X ^ 5 := by ring
    have d : X ^ 7 ≤ X ^ 7 * S := le_mul_of_one_le_right (by positivity) hS
    nlinarith
  have hSumNonneg : 0 ≤ Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 := by positivity
  calc (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1)))
      = (δ + 1) * (4 * P ^ 2) * (Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1) := by
        rw [hX, hP, hQ]; ring
    _ ≤ X * X ^ 6 * (X ^ 7 * S) := by gcongr
    _ = (m + δ + 2) ^ 14 * S := by rw [hX]; ring

private theorem homogenized_charpoly_height_le (M : BoundedMonicModel K δ Λ) (A : (𝓞 K)[X][X]) (hA :
    HasBivariateSizeBound A m L) (hnm : n ≤ m)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((mulCharpoly M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    nestedCoeffHeightSum (homogenizedQuotientCharpoly M A m n) ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) := by
  have hNatDegLe : M.g.natDegree ≤ δ := M.degree
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hCoeffZero16 := M.sized.2.2.1.2 0
  simp only [coeff_C_zero] at hCoeffZero16
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans (hCoeffZero16.2 0)
  have hℓ : Λ ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by
    have : (1 : ℝ) ≤ ((m : ℝ) + δ + 2) ^ 5 :=
        one_le_pow₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    nlinarith
  have hProdNonneg : 0 ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by positivity
  have hHeightBound : ∀ j k, StatementData.ht ((quotientCharpolyCoeff M A n j).coeff k) ≤
      (4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
          1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
        (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by
    intro j k
    refine (ht_coeff_div_pow_le (n * (M.g.natDegree - j)) M.ne_zero (hdvd j)
      (fun k => mul_charpoly_log_house_le M A hA j k) (fun k => (hCoeffZero16.2 k).trans hℓ) k).trans ?_
    have hp : (((mulCharpoly M.g A M.monic).coeff j).natDegree : ℝ) ≤ (m : ℝ) * δ * (δ + 1) := by
      exact_mod_cast (mul_charpoly_coeff_degree_le M.g A M.monic δ m M.weight hA.1
          (fun i => (hA.2 i).1) j).trans
        (weighted_degree_le_uniform_bound M j)
    have hk : ((n * (M.g.natDegree - j) : ℕ) : ℝ) ≤ (m : ℝ) * δ := by
      exact_mod_cast Nat.mul_le_mul hnm (le_trans (Nat.sub_le _ _) hNatDegLe)
    have hd : Real.log ((M.Δ.natDegree : ℝ) + 2) ≤ 2 * (δ : ℝ) ^ 3 + 1 := by
      have : (M.Δ.natDegree : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast hCoeffZero16.1
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M.Δ.natDegree + 2)
      linarith
    have hLogLe : Real.log ((((mulCharpoly M.g A M.monic).coeff j).natDegree : ℝ) + 2) ≤
        (m : ℝ) * δ * (δ + 1) + 1 := by
      have := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < ((mulCharpoly M.g A M.monic).coeff j).natDegree + 2)
      linarith
    have hLogNonneg : 0 ≤ Real.log ((M.Δ.natDegree : ℝ) + 2) :=
        Real.log_nonneg (by linarith [(M.Δ.natDegree.cast_nonneg : (0 : ℝ) ≤ _)])
    have hLogCoeffNonneg : 0 ≤ Real.log ((((mulCharpoly M.g A M.monic).coeff j).natDegree : ℝ) + 2) :=
      Real.log_nonneg
          (by linarith [(((mulCharpoly M.g A M.monic).coeff j).natDegree.cast_nonneg :
              (0 : ℝ) ≤ _)])
    gcongr
  have hB : 0 ≤ (4 * ((m : ℝ) * δ * (δ + 1)) +
      4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
      (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by positivity
  have hF := homogenized_charpoly_coord_dual (n := n) M A hA
  have hsub : (homogenizedQuotientCharpoly M A m n).support ⊆ Finset.range (M.g.natDegree + 1) := by
    rw [← hF.deg]; exact supp_subset_range_natDegree_succ
  have hsum : nestedCoeffHeightSum (homogenizedQuotientCharpoly M A m n) = ∑ j ∈ Finset.range (M.g.natDegree + 1),
      ∑ k ∈ (quotientCharpolyCoeff M A n j).support, StatementData.ht ((quotientCharpolyCoeff M A n j).coeff k) := by
    rw [nestedCoeffHeightSum, Finset.sum_subset hsub fun j _ hj => by rw [notMem_support_iff.mp hj]; simp [multivariateCoeffHeightSum]]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [coeff_homogenized_quotient_charpoly, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte,
        sourceHP_homogenize_on]
  rw [hsum]
  calc _ ≤ ∑ j ∈ Finset.range (M.g.natDegree + 1), (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        refine Finset.sum_le_sum fun j _ => (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
            hHeightBound j k).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((quotientCharpolyCoeff M A n j).support.card : ℝ) ≤ (m : ℝ) * δ * (δ + 1) + 1 := by
          exact_mod_cast (Finset.card_le_card supp_subset_range_natDegree_succ).trans
            (by simpa using (quotient_charpoly_coeff_degree_le M A hA j).trans (weighted_degree_le_uniform_bound M j))
        gcongr
    _ = (M.g.natDegree + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ (δ + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        gcongr
    _ ≤ _ := charpoly_cost_le_fourteenth_power (Nat.cast_nonneg m) (Nat.cast_nonneg δ) (by linarith)

end ImportedModelBounds

theorem exists_bounded_quotient_relation : IntegralQuotientEquationBound := by
  intro K _ _ δ m n Λ L M i Ω _ _ C y A hgen hA hnm ev hint
  have hdvd := fun j => delta_pow_dvd_charpoly_coeff M i C y A n hgen hint j
  have hd : evalBivariate ((algebraMap AlgNumbers Ω).comp i) C.t y (.C M.Δ) ≠ 0 := by
    have hMapNeZero : (M.Δ.map (algebraMap (𝓞 K) K)).map i ≠ 0 :=
      (Polynomial.map_ne_zero_iff i.injective).mpr
        ((Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero)
    intro h
    apply C.transcendental
    refine ⟨_, hMapNeZero, ?_⟩
    rw [aeval_def, eval₂_map, eval₂_map]
    simpa [evalBivariate] using h
  refine ⟨homogenizedQuotientCharpoly M A m n, hgen.2.2 ▸ homogenized_charpoly_coord_dual M A hA,
      homogenized_charpoly_height_le M A hA hnm hdvd,
    eval_homogenized_charpoly_eq_zero M A _ C.t y hgen.1 hd hdvd, fun t₀ y₀ h0 => ?_⟩
  by_cases hz : evalBivariate (RingHom.id K) t₀ y₀ (.C M.Δ) = 0
  · left
    have hCoeffZero16 := M.sized.2.2.1.2 0
    simp only [coeff_C_zero] at hCoeffZero16
    refine ht_root_le_coeff_log_house_add_one M.ne_zero hCoeffZero16.2 ?_
    simpa [evalBivariate, eval_map] using hz
  · exact Or.inr ⟨_, eval_homogenized_charpoly_eq_zero M A (RingHom.id K) t₀ y₀ h0 hz hdvd⟩

end ArithBounds.FunctionFieldReduction
