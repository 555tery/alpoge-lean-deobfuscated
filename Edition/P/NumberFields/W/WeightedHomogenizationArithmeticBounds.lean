/- Reading edition
Establishes arithmetic bounds for houses, norms, weights and products, proves that
weighted homogenization commutes with coefficient maps, and combines hypotheses for
extended polynomial systems.
-/

import P.NumberFields.W.WeightedHomogenizationSetup

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount smallSlack ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice2 hQIndep)

def HouseAndLogNormLaws : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ logNorm2 x ∧ logNorm2 x ≤ logHouse x ∧ logNorm2 (x * y) ≤ logNorm2 x + logNorm2 y

def ScaleAndWeightBounds : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (stageCount n k : ℝ) * τ l ≤ ackermannBound2 n k τ l ∧ ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : ExtendedIndex2 ι Unit s, 0 ≤ extendedVariableWeights (s := s) n k τ u l ∧ extendedVariableWeights (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, extendedVariableWeights (s := s) n k τ u (hQBound8 j () 1) = ackermannBound2 n k τ (u j) * baseWeight3 n k

def selectedProductAndLevelBounds : Prop := HouseAndLogNormLaws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) →
    M ≠ 0 → logNorm2 M ≤ k * J →
  (∀ j < s, g j ≤ hSecondCoord k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ large_level s z u M ∧ logNorm2 (z (u j)) ≤ weightDenominator k * J / 4 ∧
    0 ≤ levelWeight3 k γ j ∧ levelWeight3 k γ j + 1 / (hSecondCoord k : ℝ) ≤ g j * (logNorm2 (z (u j)) / (weightDenominator k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  large_level s z u M ≠ 0 ∧ logNorm2 (large_level s z u M) ≤ hSecondCoord k * (weightDenominator k * J)

def baseAndHomogenizingCoordinateBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ smallSlack k * J → (∀ l, logHouse (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, extendedDenominatorExponent (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤
      extendedVariableWeights (s := s) n k τ u (Sum.inl l) * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator (s := s) n k q J z u c (Sum.inl l)) - extendedDenominatorExponent (s := s) n k q J τ z u
        (Sum.inl l) * Real.log q) ≤
      weightDenominator k * J) ∧
  extendedDenominatorExponent (s := s) n k q J τ z u pairGradingTwist * Real.log q ≤ extendedVariableWeights (s := s) n k τ u pairGradingTwist * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator (s := s) n k q J z u c pairGradingTwist) - extendedDenominatorExponent (s := s) n k q J τ z u pairGradingTwist * Real.log q) ≤
        weightDenominator k * J

def factorSlotCoordinateBounds : Prop := HouseAndLogNormLaws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ smallSlack k * J → Q' * Real.log q ≤ weightDenominator k * J →
        (∀ l, logHouse (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    extendedDenominatorExponent (s := s) n k q J τ z u (hQBound8 j () a) * Real.log q ≤
        extendedVariableWeights (s := s) n k τ u (hQBound8 j () a) * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator (s := s) n k q J z u c (hQBound8 j () a)) - extendedDenominatorExponent (s := s) n k q J τ z u
        (hQBound8 j () a) * Real.log q) ≤
      weightDenominator k * J

def bezoutSlotCoordinateBounds : Prop := HouseAndLogNormLaws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ smallSlack k * J → Q' * Real.log q ≤ weightDenominator k * J → Q' * Real.log (3 + rootDiscriminantScale F) ≤
        weightDenominator k * J →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          rootDiscriminantScale F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    extendedDenominatorExponent (s := s) n k q J τ z u (hQBound8 j () a) * Real.log q ≤
        extendedVariableWeights (s := s) n k τ u (hQBound8 j () a) * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator (s := s) n k q J z u c (hQBound8 j () a)) - extendedDenominatorExponent (s := s) n k q J τ z u
        (hQBound8 j () a) * Real.log q) ≤
      weightDenominator k * J

def extendedRelationDegreeHeightBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (heightScale Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J →
      Q' + 1 ≤ heightScale →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, hasDegreeAndHeightBound k heightScale J (ρ i)) →
  ∀ i : RelationIndex κ Unit s, hasDegreeAndHeightBound (hSecondCoord k) Q' (weightDenominator k * J) (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i)

def extendedRelationVanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
  (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : RelationIndex κ Unit s,
    aeval (fun l => (extendedNumerator n k q J z u c l : F) / (q : F) ^ extendedDenominatorExponent n k q J τ z u l)
        (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, extendedNumerator n k q J z u c (unitSlotIndex (ι := ι) s j) = z (u j)

def weightedHomogenizeMapLaw : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R')
    (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (weightedHomogenize2 (s := s) w E U) =
      weightedHomogenize2 (s := s) w E (MvPolynomial.map σ U)

def mappedRelationDegreeWeightBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ relationWeightSup n k τ ρ i) ∧
    relationWeightSup n k τ ρ i ≤ (n + 1) * k ^ 3

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount smallSlack ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice2 hQIndep)

private theorem nonneg_of_log_house_le_mul2 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hIndexJ : 0 < J)
    (h : logHouse x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ logHouse x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hIndexJ
  linarith

theorem extended_setup_of_bounds (hH : HouseAndLogNormLaws) (hW : ScaleAndWeightBounds) (hP : selectedProductAndLevelBounds) : ExtendedSetup := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M hIndexJ hz hu hM hLeJ
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => nonneg_of_log_house_le_mul2 hIndexJ (hz l).1
  exact ⟨hTauNonneg, (hW ι n s k τ u hn hnk fun l => ⟨hTauNonneg l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M hIndexJ hz hu hM hLeJ⟩

theorem extended_relation_bounds_and_vanishing (hS : extendedRelationDegreeHeightBounds) (hV : extendedRelationVanishing) : ExtendedRelationBoundsAndVanishing := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ heightScale Q' J z ρ u τ q c hIndexJ hQ hτ hρ hq
  obtain ⟨hVanishing, hLenBound⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk heightScale Q' J ρ u τ hIndexJ hQ hτ (fun i => (hρ i).1) i, hVanishing i⟩, hLenBound⟩

theorem extended_relation_map_and_bounds (hM : weightedHomogenizeMapLaw) (hW : mappedRelationDegreeWeightBounds) : ExtendedRelationMapAndBounds := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (ackermannBound2 n k τ) (relationWeightSup n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [extendedRelationPolys]

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open NumberField

namespace LogHouseArithmetic

theorem integer_log_height_nonneg8 (a : ℤ) : 0 ≤ integerLogHeight a := Real.log_nonneg (le_max_left _ _)

theorem integer_log_height_mul_le9 (a b : ℤ) : integerLogHeight (a * b) ≤ integerLogHeight a + integerLogHeight b := by
  unfold integerLogHeight
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le ha hb) ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem abs_int_norm_le_house_pow_finrank3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow (x : F) σ
  have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; push_cast; rfl
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hcast, ← Real.norm_eq_abs]
  calc ‖((Algebra.norm ℚ (x : F) : ℚ) : ℝ)‖ = ‖Algebra.norm ℚ (x : F)‖ := Rat.norm_cast_real _
    _ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := h
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
        exact mul_le_mul_of_nonneg_right (norm_embedding_le_house (x : F) σ)
          (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

end LogHouseArithmetic

open LogHouseArithmetic in
theorem house_and_log_norm_laws : HouseAndLogNormLaws := by
  intro F _ _ x y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨fun hx => one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe x)
      (RingOfIntegers.coe_ne_zero_iff.mpr hx), fun w => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w.norm_embedding_eq]
    exact norm_embedding_le_house _ _
  · obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F →+* ℂ => ‖φ (x : F)‖₊)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    rw [InfinitePlace.apply, house_eq_sup', hφ, coe_nnnorm]
  · exact div_nonneg (integer_log_height_nonneg8 _) hd.le
  · unfold logNorm2 ArithmeticCore.HeightElimination.logHouse integerLogHeight
    rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    refine max_le (one_le_pow₀ (le_max_left _ _)) ((abs_int_norm_le_house_pow_finrank3 x).trans ?_)
    exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _
  · unfold logNorm2
    rw [map_mul, ← add_div]
    exact div_le_div_of_nonneg_right (integer_log_height_mul_le9 _ _) hd.le

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (hQBound8 stageCount smallSlack ackermannBound2 weightDenominator baseWeight3 variableWeights weightedDegree2)

namespace WeightedDegreeRuleProofs

theorem scaleConst_cast (n k : ℕ) : (stageCount n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [stageCount]

theorem hLamSqBound {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound2
  rw [Nat.ceil_le, scaleConst_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem small_slack_pos_and_le (k : ℕ) (hk : 1 ≤ k) : 0 < smallSlack k ∧ smallSlack k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKPowSix : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold smallSlack
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem inv_scale_const_pos_and_le (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (stageCount n k : ℝ) ∧ 1 / (stageCount n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hFourLe : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [scaleConst_cast]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) hFourLe⟩

theorem four_le_weight_denominator (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ weightDenominator k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [weightDenominator, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem div_weight_denominator_mem_quarter (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / weightDenominator k ∧ a / weightDenominator k ≤ 1 / 4 := by
  have h4 := four_le_weight_denominator k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem base_weight_nonneg_le_quarter (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ baseWeight3 n k ∧ baseWeight3 n k ≤ 1 / 4 := by
  have := small_slack_pos_and_le k hk
  have := inv_scale_const_pos_and_le n k hk
  exact div_weight_denominator_mem_quarter k hk (by linarith) (by linarith)

theorem mul_sq_mul_base_weight_le_quarter (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseWeight3 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hKLeKFourth : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseWeight3 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold baseWeight3 smallSlack weightDenominator
    rw [scaleConst_cast]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := div_weight_denominator_mem_quarter k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity)
      (by linarith)
  simpa [weightDenominator] using this.2

theorem rounded_weight_mul_base_weight_le_quarter {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (ackermannBound2 n k τ l : ℝ) * baseWeight3 n k ∧ (ackermannBound2 n k τ l : ℝ) * baseWeight3 n k ≤
        1 / 4 := by
  have ht := base_weight_nonneg_le_quarter n k hk
  have hκ : (ackermannBound2 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast hLamSqBound n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (ackermannBound2 n k τ l : ℝ) * baseWeight3 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseWeight3 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := mul_sq_mul_base_weight_le_quarter n k hk hnk

theorem weighted_degree_X3 {ι : Type} (w : ι → ℕ) (i : ι) : weightedDegree2 w (X i : MvPolynomial ι ℤ) = w i := by
  simp [weightedDegree2, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end WeightedDegreeRuleProofs

open WeightedDegreeRuleProofs in
theorem weighted_degree_rules_holds : ScaleAndWeightBounds := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := base_weight_nonneg_le_quarter n k hk
  have he := small_slack_pos_and_le k hk
  have hr := inv_scale_const_pos_and_le n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, hLamSqBound n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact rounded_weight_mul_base_weight_le_quarter n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [extendedVariableWeights, variableWeights, selectedVariableFamily, weighted_degree_X3] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [four_le_weight_denominator k hk])
      · simpa [one_div] using rounded_weight_mul_base_weight_le_quarter n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using div_weight_denominator_mem_quarter k hk (a := 1 / 4 + smallSlack k) (by linarith) (by linarith)
      · simpa [one_div] using div_weight_denominator_mem_quarter k hk (a := 1 / (stageCount n k : ℝ) + 2 * smallSlack k) (by linarith)
            (by linarith)
  · simp [extendedVariableWeights, variableWeights, hQBound8, selectedVariableFamily, weighted_degree_X3]

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (hSecondCoord weightDenominator levelWeight3)

namespace SelectedProductBounds

variable {F : Type} [Field F] [NumberField F]

theorem log_norm_zero (hH : HouseAndLogNormLaws) : logNorm2 (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : logHouse (0 : 𝓞 F) = 0 := by simp [ArithmeticCore.HeightElimination.logHouse, NumberField.house]
  linarith

theorem log_norm_mul_prod_le (hH : HouseAndLogNormLaws) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    logNorm2 (M * ∏ i ∈ Finset.range t, f i) ≤ logNorm2 M + ∑ i ∈ Finset.range t, logNorm2 (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end SelectedProductBounds

open SelectedProductBounds in
theorem selected_product_and_level_bounds_holds : selectedProductAndLevelBounds := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M hIndexJ hz hg hM hLeJ
  have hkPos2 : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hkPos2
  have hkPosReal : (0 : ℝ) < k := by linarith
  have hkNe : (k : ℝ) ≠ 0 := ne_of_gt hkPosReal
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr hkPosReal
  have hL : ∀ j, 0 ≤ logNorm2 (z (u j)) ∧ logNorm2 (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have hzNe : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, log_norm_zero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : large_level s z u M ≠ 0 := by
    unfold large_level
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hzNe j j.isLt
  have hCastEq : ((weightDenominator k : ℕ) : ℝ) = 4 * k := by simp [weightDenominator]
  have hCardBoundCast : ((hSecondCoord k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [hSecondCoord]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨hgLower, hgUpper, hγ'⟩ := hg j hj
    have hFourKPos : (0 : ℝ) < 4 * k := by linarith
    have e1 : levelWeight3 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [levelWeight3, hCastEq]
    refine ⟨?_, hzNe j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans hgLower (le_trans (Nat.le_self_pow (by norm_num) k)
          (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold large_level
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i))
          (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [hCastEq]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) hFourKPos.le
    · have e2 : (g j : ℝ) * (logNorm2 (z (u j)) / ((weightDenominator k : ℕ) * J)) =
          (g j * (logNorm2 (z (u j)) / J)) / (4 * k) := by
        rw [hCastEq]; field_simp
      rw [e1, e2, hCardBoundCast]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) =
          (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have hPowLe : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have hInvLe : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hDivLe : (γ j + 1 / k) / (4 * k) ≤ (g j * (logNorm2 (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have hLogRatioLe : logNorm2 (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ hIndexJ]; linarith [(hL j).2]
      have hLogRatioNonneg : 0 ≤ logNorm2 (z (u j)) / J := div_nonneg (hL j).1 hIndexJ.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast hgLower
      have := mul_le_mul hgk hLogRatioLe hLogRatioNonneg (by linarith)
      nlinarith
  · have hLogBound : logNorm2 (large_level s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold large_level
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (log_norm_mul_prod_le hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, logNorm2 (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [hCardBoundCast, hCastEq]
    have hOneLePow : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right hOneLePow (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open MvPolynomial

theorem mapLattice : weightedHomogenizeMapLaw := by
  intro ι s R R' _ _ σ w E U
  unfold weightedHomogenize2
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end
