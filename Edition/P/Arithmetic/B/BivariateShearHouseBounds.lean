/- Reading edition
Bounds the house norm of a sheared bivariate polynomial using coefficient estimates, a
support cardinality bound, and inequalities for sums and powers.
-/

import P.Arithmetic.M.MonicShearedPlanePolynomial
import P.Arithmetic.B.BivariatePolynomialHouseNorm

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.boundedShearedPlaneModel
open NumberField Polynomial PlaneModel2

variable {K : Type} [Field K] [NumberField K]

theorem bivariate_house_norm_C_C (r : 𝓞 K) : houseSum (C (C r)) = house (r : K) := by
  rw [house_sum_C]
  by_cases h : r = 0
  · subst h
    simp [house]
  · rw [support_C h, Finset.sum_singleton, coeff_C_zero]

theorem bivariate_house_norm_X_le_one : houseSum (X : (𝓞 K)[X][X]) ≤ 1 := by
  have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
  rw [houseSum, support_X, Finset.sum_singleton, coeff_X_one, ← C_1, support_C one_ne_zero, Finset.sum_singleton,
    coeff_C_zero]
  simp [h1]

theorem bivariate_house_norm_C_X_le_one : houseSum (C X : (𝓞 K)[X][X]) ≤ 1 := by
  rw [house_sum_C]
  simp [house]

theorem bivariate_house_norm_sum_le {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    houseSum (∑ i ∈ s, F i) ≤ ∑ i ∈ s, houseSum (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [houseSum]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (house_sum_add_le _ _).trans (by linarith)

theorem bivariate_house_norm_pow_le2 {P : (𝓞 K)[X][X]} {B : ℝ} (hB : 1 ≤ B) (h : houseSum P ≤ B) (n : ℕ) :
    houseSum (P ^ n) ≤ B ^ n :=
  (house_sum_pow_le P n).trans (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hB h) n)

theorem house_nat_cast_of_integers (n : ℕ) : house (((n : 𝓞 K) : K)) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

theorem bivariate_support_card_le2 {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ toExponent2 ∈ G.support, toExponent2 0 ≤ δ ∧ toExponent2 1 ≤ δ := by
    intro toExponent2 hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun toExponent2 ↦ (toExponent2 0, toExponent2 1)) ?_ ?_
        · intro toExponent2 hmo
          have := hle toExponent2 hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem shear_coefficient_and_house_norm_bounds (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ N κ : ℕ} (hN : 1 ≤ N) (hDegLeDelta : N ≤ δ)
    (hG : G₀.totalDegree ≤ N) (hκ : κ ≤ N) {E : ℝ} (hEBound : 1 ≤ E) (hE : ∀ d, house ((G₀.coeff d : 𝓞 K) : K) ≤ E) :
    house (((topDegreeSpecialization G₀ N).eval (κ : 𝓞 K) : 𝓞 K) : K) ≤ 2 * E * ((δ : ℝ) + 1) ^ (δ + 2) ∧
      houseSum (shearMatrix G₀ N ((topDegreeSpecialization G₀ N).eval (κ : 𝓞 K)) κ) ≤ (2 * E * ((δ :
          ℝ) + 1) ^ (δ + 2)) ^ (2 * δ + 2) := by
  set D : ℝ := (δ : ℝ) + 1 with hDDef
  set a : 𝓞 K := (topDegreeSpecialization G₀ N).eval (κ : 𝓞 K) with ha
  set B : ℝ := 2 * E * D ^ (δ + 2) with hB
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hN.trans hDegLeDelta
  have hD1 : 1 ≤ D := by rw [hDDef]; linarith
  have hKappaLe12 : (κ : ℝ) ≤ D := by
    rw [hDDef]
    have : (κ : ℝ) ≤ δ := by exact_mod_cast hκ.trans hDegLeDelta
    linarith
  have hKey9 : (δ : ℝ) ≤ D := by rw [hDDef]; linarith
  have hS : (G₀.support.card : ℝ) ≤ D ^ 2 := by
    rw [hDDef]; exact_mod_cast bivariate_support_card_le2 G₀ (hG.trans hDegLeDelta)
  have hDCondition : ∀ n, 1 ≤ D ^ n := fun n ↦ one_le_pow₀ hD1
  have hConditions : 1 ≤ E * D ^ (δ + 2) := by nlinarith [hDCondition (δ + 2)]
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have hTwoLe : 2 ≤ B := by rw [hB]; nlinarith
  have hB0 : 0 ≤ B := by linarith
  have hHeightSum : D ≤ B := by
    have h := pow_le_pow_right₀ hD1 (show 1 ≤ δ + 2 by omega)
    rw [pow_one] at h
    rw [hB]; nlinarith
  have haK : ((a : 𝓞 K) : K) = ∑ d ∈ G₀.support,
      (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0) := by
    rw [ha, topDegreeSpecialization, eval_finset_sum]
    change algebraMap (𝓞 K) K _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have hUpperBound10 : house ((a : 𝓞 K) : K) ≤ E * D ^ (δ + 2) := by
    rw [haK]
    refine (house_sum_le_sum_house _ _).trans ?_
    have hValLe7 : ∀ d ∈ G₀.support, house (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0)
        ≤ E * D ^ δ := fun d hd ↦ by
      have hs := sum_exponents_le_of_total_degree_le2 hG hd
      split_ifs
      · refine (house_mul_le _ _).trans ?_
        refine mul_le_mul (hE d) ((house_pow_le _ _).trans ?_) (house_nonneg _) (by linarith)
        have hk : house (κ : K) = κ := by simpa using house_nat_cast_of_integers (K := K) κ
        rw [hk]
        calc (κ : ℝ) ^ d 0 ≤ D ^ d 0 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKappaLe12 _
          _ ≤ D ^ δ := pow_le_pow_right₀ hD1 (by omega)
      · simp only [house, map_zero, norm_zero]
        positivity
    calc _ ≤ ∑ d ∈ G₀.support, E * D ^ δ := Finset.sum_le_sum hValLe7
      _ = G₀.support.card * (E * D ^ δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D ^ δ) := mul_le_mul_of_nonneg_right hS (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      _ = E * D ^ (δ + 2) := by ring
  refine ⟨hUpperBound10.trans (by rw [hB]; linarith), ?_⟩
  have hc : ∀ d, houseSum (C (C (G₀.coeff d))) ≤ E := fun d ↦ by rw [bivariate_house_norm_C_C]; exact hE d
  have hA : houseSum (C (C a)) ≤ E * D ^ (δ + 2) := by rw [bivariate_house_norm_C_C]; exact hUpperBound10
  have hκs : houseSum (C (C (κ : 𝓞 K))) ≤ D := by rw [bivariate_house_norm_C_C, house_nat_cast_of_integers]; exact hKappaLe12
  have hCMulXLe : ∀ r : 𝓞 K, houseSum (C (C r * X)) ≤ houseSum (C (C r)) := fun r ↦ by
    rw [map_mul]
    refine (house_sum_mul_le _ _).trans ?_
    nlinarith [bivariate_house_norm_C_X_le_one (K := K), house_sum_nonneg (C (C r))]
  have hKappaXBound : houseSum (C (C (κ : 𝓞 K)) * X) ≤ D := by
    refine (house_sum_mul_le _ _).trans ?_
    nlinarith [bivariate_house_norm_X_le_one (K := K), house_sum_nonneg (C (C (κ : 𝓞 K)))]
  have hLin2 : houseSum (ratio_scalar_descends a κ) ≤ B := by
    rw [ratio_scalar_descends]
    refine (house_sum_add_le _ _).trans ?_
    have h1 := (hCMulXLe a).trans hA
    have h2 : D ≤ E * D ^ (δ + 2) := by nlinarith [pow_le_pow_right₀ hD1 (by omega : 1 ≤ δ + 2), pow_one D]
    rw [hB]; linarith
  have hX1 : ∀ n, houseSum ((X : (𝓞 K)[X][X]) ^ n) ≤ 1 := fun n ↦ by
    simpa using bivariate_house_norm_pow_le2 le_rfl bivariate_house_norm_X_le_one n
  have htail : ∀ p, houseSum (aggregate a κ p) ≤ p * B ^ (p - 1) := fun p ↦ by
    refine (bivariate_house_norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range p, B ^ (p - 1) := Finset.sum_le_sum fun i hi ↦ by
            rw [Finset.mem_range] at hi
            refine (house_sum_mul_le _ _).trans ?_
            calc _ ≤ B ^ i * B ^ (p - 1 - i) := mul_le_mul (bivariate_house_norm_pow_le2 hB1 hLin2 i)
                    (bivariate_house_norm_pow_le2 hB1 (hKappaXBound.trans hHeightSum) _) (house_sum_nonneg _)
                    (by positivity)
              _ = B ^ (p - 1) := by rw [← pow_add]; congr 1; omega
      _ = p * B ^ (p - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hValLe7 : ∀ d ∈ G₀.support, houseSum (term G₀ N a κ d) ≤ E * δ * B ^ (2 * δ) := fun d hd ↦ by
    have hs := sum_exponents_le_of_total_degree_le2 hG hd
    unfold term
    split_ifs with h
    · rw [map_mul, map_pow, map_mul, map_pow]
      refine (house_sum_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (house_sum_nonneg _)).trans ?_
      rw [mul_one]
      refine (house_sum_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (house_sum_mul_le _ _) (house_sum_nonneg _)).trans ?_
      have h1 := bivariate_house_norm_pow_le2 hB1 (hA.trans (by rw [hB]; linarith)) (N - 1 - (d 0 + d 1))
      have h2 := bivariate_house_norm_pow_le2 hB1 hLin2 (d 0)
      have h4 : 0 ≤ B ^ (2 * δ) := pow_nonneg hB0 _
      calc houseSum (C (C (G₀.coeff d))) * houseSum (C (C a) ^ (N - 1 - (d 0 + d 1))) *
            houseSum (ratio_scalar_descends a κ ^ d 0) ≤ E * B ^ (N - 1 - (d 0 + d 1)) * B ^ d 0 :=
            mul_le_mul (mul_le_mul (hc d) h1 (house_sum_nonneg _) (by linarith)) h2 (house_sum_nonneg _)
              (mul_nonneg (by linarith) (pow_nonneg hB0 _))
        _ = E * B ^ (N - 1 - (d 0 + d 1) + d 0) := by rw [pow_add]; ring
        _ ≤ E * B ^ (2 * δ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by linarith)
        _ = E * 1 * B ^ (2 * δ) := by ring
        _ ≤ E * δ * B ^ (2 * δ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 (by linarith)) h4
    · refine (house_sum_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (house_sum_nonneg _)).trans ?_
      rw [mul_one]
      refine (house_sum_mul_le _ _).trans ?_
      have hdNonneg : (d 0 : ℝ) ≤ δ := by exact_mod_cast (show d 0 ≤ δ by omega)
      calc houseSum (C (C (G₀.coeff d) * X)) * houseSum (aggregate a κ (d 0)) ≤ E * (δ * B ^ (2 * δ)) := by
            refine mul_le_mul ((hCMulXLe _).trans (hc d)) ((htail _).trans ?_) (house_sum_nonneg _) (by linarith)
            exact mul_le_mul hdNonneg (pow_le_pow_right₀ hB1 (by omega)) (pow_nonneg hB0 _) (by linarith)
        _ = E * δ * B ^ (2 * δ) := by ring
  have hsum : houseSum (∑ d ∈ G₀.support, term G₀ N a κ d) ≤ B ^ (2 * δ + 1) := by
    refine (bivariate_house_norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ d ∈ G₀.support, E * δ * B ^ (2 * δ) := Finset.sum_le_sum hValLe7
      _ = G₀.support.card * (E * δ * B ^ (2 * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D * B ^ (2 * δ)) := mul_le_mul hS (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKey9 (by linarith)) (pow_nonneg hB0 _)) (mul_nonneg (mul_nonneg (by linarith)
            (by linarith)) (pow_nonneg hB0 _)) (pow_nonneg (by linarith) _)
      _ = (E * D ^ 3) * B ^ (2 * δ) := by ring
      _ ≤ B * B ^ (2 * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB0 _)
          have h3 : D ^ 3 ≤ D ^ (δ + 2) := pow_le_pow_right₀ hD1 (by omega)
          have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ E)
          rw [hB]; nlinarith [hConditions]
      _ = B ^ (2 * δ + 1) := by ring
  rw [shearMatrix]
  refine (house_sum_add_le _ _).trans ?_
  have h1 := hX1 N
  have h2 : 1 ≤ B ^ (2 * δ + 1) := one_le_pow₀ hB1
  calc _ ≤ B ^ (2 * δ + 1) + B ^ (2 * δ + 1) := by linarith
    _ = 2 * B ^ (2 * δ + 1) := by ring
    _ ≤ B * B ^ (2 * δ + 1) := mul_le_mul_of_nonneg_right hTwoLe (pow_nonneg hB0 _)
    _ = B ^ (2 * δ + 2) := by ring

end ArithmeticCore.EffectiveDiophantineBounds.boundedShearedPlaneModel
