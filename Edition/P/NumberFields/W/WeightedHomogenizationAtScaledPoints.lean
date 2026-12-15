/- Reading edition
Derives the evaluation formula for weighted homogenization and verifies that the extended
relations vanish at the point scaled by powers of a prime.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount smallSlack ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice hQIndep)

namespace MainProof6

section Hom
variable {ι : Type} {s : ℕ}

theorem aeval_monomial_mul_pow_weight2 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem homogenize_eq_sum_rename_mul_pow {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    weightedHomogenize2 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (pairGradingTwist : ExtendedIndex2 ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold weightedHomogenize2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem aeval_homogenize_of_scaled_vars {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : ExtendedIndex2 ι Unit s → A) (y : ι → A) (hx : ∀ i, x (Sum.inl i) = y i * x pairGradingTwist ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (weightedHomogenize2 (s := s) w E U) = x pairGradingTwist ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x pairGradingTwist ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [homogenize_eq_sum_rename_mul_pow, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_monomial_mul_pow_weight2, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem aeval_coe_eq_coe_eval (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def trivialAbelianVariety (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : ExtendedIndex2 ι Unit s → F :=
  fun l => (extendedNumerator n k q J z u c l : F) / (q : F) ^ extendedDenominatorExponent n k q J τ z u l

theorem scaled_point_homogenizing_coord (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    trivialAbelianVariety (s := s) n k q J τ z u c pairGradingTwist = 1 / (q : F) ^ hQIndep n k q J := by
  simp [trivialAbelianVariety, extendedNumerator, extendedDenominatorExponent, pairGradingTwist]

theorem scaled_point_inl (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    trivialAbelianVariety (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * trivialAbelianVariety (s := s) n k q J τ z u c pairGradingTwist ^ ackermannBound2 n k τ l := by
  rw [scaled_point_homogenizing_coord, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem aeval_homogenized_relation_zero {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (trivialAbelianVariety (s := s) n k q J τ z u c) (weightedHomogenize2 (s := s) (ackermannBound2 n k τ) (relationWeightSup n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ relationWeightSup n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound2 n k τ) a) ha
  rw [aeval_homogenize_of_scaled_vars (ackermannBound2 n k τ) (relationWeightSup n k τ ρ i) (ρ i) _ (fun l => (z l : F)) (scaled_point_inl n k q J τ z u c) hE,
    aeval_coe_eq_coe_eval, hρ i]
  simp

theorem aeval_slot_product_relation_zero {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (trivialAbelianVariety (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (hQBound8 j () 0) * X (hQBound8 j () 1) : MvPolynomial (ExtendedIndex2 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [trivialAbelianVariety, extendedNumerator, extendedDenominatorExponent, hQBound8]
  field_simp
  ring

theorem aeval_slot_unit_relation_zero {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (trivialAbelianVariety (s := s) n k q J τ z u c)
      (X (hQBound8 j () 2) * X pairGradingTwist + X (hQBound8 j () 3) * X (hQBound8 j () 0) - 1 : MvPolynomial (ExtendedIndex2 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, scaled_point_homogenizing_coord]
  simp [trivialAbelianVariety, extendedNumerator, extendedDenominatorExponent, hQBound8]
  field_simp
  ring

end Field

end MainProof6

open MainProof6 in
theorem extended_relations_vanish : extendedRelationVanishing := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have hqNeZero : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (trivialAbelianVariety n k q J τ z u c) (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact aeval_homogenized_relation_zero hρ i
    · cases f
      fin_cases a
      · exact aeval_slot_product_relation_zero hqNeZero j
      · exact aeval_slot_unit_relation_zero hqNeZero j
  · simp only [unitSlotIndex, stageChoice, hj, ↓reduceDIte]
    rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous
