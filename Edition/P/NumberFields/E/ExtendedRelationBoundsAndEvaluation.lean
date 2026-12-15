/- Reading edition
Proves degree and coefficient height bounds for extended relations, verifies their
vanishing at scaled coordinates, and controls support weights after coefficient maps.
-/

import P.NumberFields.W.WeightedHomogenizationArithmeticBounds
import P.NumberFields.P.PrimePowerScalingAndSlotHeightBounds

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount ackermannBound2 hSecondCoord weightDenominator)

namespace ExtendedRelationBounds

section NumberFields5
variable {F : Type} [Field F] [NumberField F]

theorem log_house_eq_zero_of_house_le_one {x : 𝓞 F} (hx : house (x : F) ≤ 1) : logHouse x = 0 := by
  simp [logHouse, max_eq_left hx]

theorem log_house_zero_of_zero_or_one_or_neg {x : 𝓞 F} (hx : x = 0 ∨ x = 1 ∨ x = -1) : logHouse x = 0 := by
  apply log_house_eq_zero_of_house_le_one
  rcases hx with rfl | rfl | rfl
  · have h := house_intCast (K := F) 0
    simp at h
    simp [h]
  · have h := house_intCast (K := F) 1
    simp at h
    simp [h]
  · have h := house_intCast (K := F) (-1)
    simp at h
    simp [h]

theorem log_house_nonneg7 (x : 𝓞 F) : 0 ≤ logHouse x := Real.log_nonneg (le_max_left _ _)

end NumberFields5

section Weights
variable {ι : Type}

theorem hLamSqBound (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : ackermannBound2 n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold ackermannBound2 stageCount
  apply Nat.ceil_le.mpr
  push_cast
  have h1 := (hτ l).2
  have h2 : (0 : ℝ) ≤ (n + 1) * k ^ 2 := by positivity
  nlinarith

theorem weight_le_max_mul_exponent_sum (w : ι → ℕ) (K : ℕ) (hw : ∀ l, w l ≤ K) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ K * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm K]
  exact Nat.mul_le_mul_left _ (hw l)

end Weights

section Indexing
variable {ι : Type} {s : ℕ}

def extendExponent2 (a : ι →₀ ℕ) (e : ℕ) : ExtendedIndex2 ι Unit s →₀ ℕ :=
  Finsupp.mapDomain Sum.inl a + Finsupp.single (pairGradingTwist : ExtendedIndex2 ι Unit s) e

theorem extend_exponent_inl (a : ι →₀ ℕ) (e : ℕ) (l : ι) : extendExponent2 (s := s) a e (Sum.inl l) = a l := by
  simp [extendExponent2, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, pairGradingTwist]

theorem complemented_exponent_sum (a : ι →₀ ℕ) (e : ℕ) :
    ((extendExponent2 (s := s) a e).sum fun _ e => e) = (a.sum fun _ e => e) + e := by
  unfold extendExponent2
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem homogenized_exponent_injective2 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : extendExponent2 (s := s) a (E - Finsupp.weight w a) = extendExponent2 (s := s) b (E - Finsupp.weight w b)) :
        a = b := by
  ext l
  rw [← extend_exponent_inl (s := s) a (E - Finsupp.weight w a) l, h, extend_exponent_inl]

theorem homogenized_coeff_eq_or_zero {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R)
    (b : ExtendedIndex2 ι Unit s →₀ ℕ) :
    (weightedHomogenize2 (s := s) w E U).coeff b = 0 ∨ ∃ a, (weightedHomogenize2 (s := s) w E U).coeff b = U.coeff a := by
  classical
  have hsum : (weightedHomogenize2 (s := s) w E U).coeff b =
      ∑ a ∈ U.support, if extendExponent2 (s := s) a (E - Finsupp.weight w a) = b then U.coeff a else 0 := by
    unfold weightedHomogenize2
    rw [coeff_sum]
    simp only [coeff_monomial, extendExponent2]
    exact Finset.sum_congr rfl fun a _ => by congr
  rw [hsum]
  by_cases h : ∃ a ∈ U.support, extendExponent2 (s := s) a (E - Finsupp.weight w a) = b
  · obtain ⟨a, ha, hab⟩ := h
    right
    refine ⟨a, ?_⟩
    rw [Finset.sum_eq_single_of_mem a ha (fun a' _ hNonzero => by
      rw [ite_eq_right_iff]
      intro h'
      exact (hNonzero (homogenized_exponent_injective2 w E (h'.trans hab.symm))).elim),
      ite_eq_left_iff.mpr fun h' => (h' hab).elim]
  · left
    refine Finset.sum_eq_zero fun a ha => by
      rw [ite_eq_right_iff]
      intro h'
      exact (h ⟨a, ha, h'⟩).elim

theorem homogenized_total_degree_le {R : Type} [CommSemiring R] (w : ι → ℕ) (E D : ℕ) (U : MvPolynomial ι R)
    (hU : U.totalDegree ≤ D) : (weightedHomogenize2 (s := s) w E U).totalDegree ≤ D + E := by
  unfold weightedHomogenize2
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((extendExponent2 (s := s) a (E - Finsupp.weight w a)).sum fun _ e => e) ≤ D + E
  rw [complemented_exponent_sum]
  exact Nat.add_le_add ((le_totalDegree ha).trans hU) (Nat.sub_le _ _)

end Indexing

section Small
variable {σ R : Type} [CommRing R]

theorem total_degree_x_le_one3 (v : σ) : (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp [Finsupp.sum_single_index]

theorem total_degree_x_mul_x_le_two (a b : σ) : (X a * X b : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (total_degree_x_le_one3 a) (total_degree_x_le_one3 b))

theorem X_mul_X_eq_monomial (a b : σ) :
    (X a * X b : MvPolynomial σ R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem coeff_X_sub_mul_zero_or_unit_sign (v a b : σ) (hva : v ≠ a) (hvb : v ≠ b) (m : σ →₀ ℕ) :
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨
        (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
      (X v - X a * X b : MvPolynomial σ R).coeff m = -1 := by
  classical
  have hNonzero : Finsupp.single v 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
    intro h
    have := congrArg (fun f => f v) h
    simp [Ne.symm hva, Ne.symm hvb] at this
  rw [X_mul_X_eq_monomial, MvPolynomial.coeff_sub, coeff_X, coeff_monomial]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hNonzero
  · simp
  · simp
  · simp

theorem coeff_mul_add_mul_sub_one_sign (c t d a : σ) (hcd : c ≠ d) (hca : c ≠ a) (m : σ →₀ ℕ) :
    (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 0 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 1 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = -1 := by
  classical
  have h12 : Finsupp.single c 1 + Finsupp.single t 1 ≠ Finsupp.single d 1 + Finsupp.single a 1 := by
    intro h
    have := congrArg (fun f => f c) h
    simp [Finsupp.single_apply, Ne.symm hcd, Ne.symm hca] at this
  have h1 : Finsupp.single c 1 + Finsupp.single t 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f c) h
    simp at this
  have h2 : Finsupp.single d 1 + Finsupp.single a 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f d) h
    simp at this
  rw [X_mul_X_eq_monomial, X_mul_X_eq_monomial, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial,
      coeff_monomial,
    MvPolynomial.coeff_one]
  split_ifs with e1 e2 hCase10 hCase10 e2 hCase10 hCase10
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans hCase10.symm) h1
  · simp
  · exact absurd (e2.trans hCase10.symm) h2
  · simp
  · simp
  · simp

end Small

section Slow
variable {F : Type} [Field F] [NumberField F] {σ : Type}

theorem degree_height_bound_of_signed_coeffs (K Q : ℕ) (J : ℝ) (P : MvPolynomial σ (𝓞 F)) (hK : 2 ≤ K) (hIndexJ : 0 ≤ J)
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) :
        hasDegreeAndHeightBound K Q J P := by
  refine ⟨hP.trans hK, fun m => ?_⟩
  rw [log_house_zero_of_zero_or_one_or_neg (hc m), mul_zero]
  exact hIndexJ

end Slow

theorem add_mul_sq_mul_le_card_bound (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ hSecondCoord k := by
  unfold hSecondCoord
  have h1 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 8 :=
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * k ^ 8 := by gcongr; omega
  omega

end ExtendedRelationBounds

open ExtendedRelationBounds in
theorem extended_relations_degree_height_bound : extendedRelationDegreeHeightBounds := by
  intro F _ _ ι κ n s k hn hnk hParam Q' J ρ u τ hIndexJ hQ hτ hρ i
  have hk : 1 ≤ k := le_trans hn hnk
  have hOneLe : (1 : ℝ) ≤ (weightDenominator k : ℝ) := by
    unfold weightDenominator
    exact_mod_cast (by omega : 1 ≤ 4 * k)
  have hJ' : 0 ≤ (weightDenominator k : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) hIndexJ.le
  have hK : 2 ≤ hSecondCoord k := by
    unfold hSecondCoord
    have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
    omega
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show hasDegreeAndHeightBound (hSecondCoord k) Q' (weightDenominator k * J) (weightedHomogenize2 (s := s) (ackermannBound2 n k τ) (relationWeightSup n k τ ρ i) (ρ i))
    have hE : relationWeightSup n k τ ρ i ≤ (n + 1) * k ^ 2 * k := by
      unfold relationWeightSup
      refine Finset.sup_le fun b hb => ?_
      exact (weight_le_max_mul_exponent_sum _ _ (hLamSqBound n k τ hτ) b).trans
        (Nat.mul_le_mul_left _ ((le_totalDegree hb).trans (hρ i).1))
    refine ⟨(homogenized_total_degree_le _ _ k _ (hρ i).1).trans ?_, fun b => ?_⟩
    · exact (Nat.add_le_add_left hE k).trans (add_mul_sq_mul_le_card_bound n k hk hnk)
    · rcases homogenized_coeff_eq_or_zero (s := s) (ackermannBound2 n k τ) (relationWeightSup n k τ ρ i) (ρ i) b with h | ⟨c, h⟩
      · rw [h, log_house_zero_of_zero_or_one_or_neg (Or.inl rfl), mul_zero]
        exact hJ'
      · rw [h]
        have hQLe : (Q' : ℝ) ≤ hParam := by exact_mod_cast (by omega : Q' ≤ hParam)
        calc (Q' : ℝ) * logHouse ((ρ i).coeff c) ≤ hParam * logHouse ((ρ i).coeff c) :=
              mul_le_mul_of_nonneg_right hQLe (log_house_nonneg7 _)
          _ ≤ J := (hρ i).2 c
          _ ≤ weightDenominator k * J := le_mul_of_one_le_left hIndexJ.le hOneLe
  · fin_cases a
    · show hasDegreeAndHeightBound (hSecondCoord k) Q' (weightDenominator k * J) (X (Sum.inl (u j)) - X (hQBound8 j f 0) * X (hQBound8 j f 1))
      refine degree_height_bound_of_signed_coeffs _ _ _ _ hK hJ' ?_
          (coeff_X_sub_mul_zero_or_unit_sign _ _ _ (by simp [hQBound8]) (by simp [hQBound8]))
      exact (totalDegree_sub _ _).trans (max_le ((total_degree_x_le_one3 _).trans (by norm_num))
        (total_degree_x_mul_x_le_two _ _))
    · show hasDegreeAndHeightBound (hSecondCoord k) Q' (weightDenominator k * J) (X (hQBound8 j f 2) * X pairGradingTwist + X (hQBound8 j f 3) * X (hQBound8 j f 0) - 1)
      refine degree_height_bound_of_signed_coeffs _ _ _ _ hK hJ' ?_
        (coeff_mul_add_mul_sub_one_sign _ _ _ _ (by simp [hQBound8]) (by simp [hQBound8]))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (total_degree_x_mul_x_le_two _ _) (total_degree_x_mul_x_le_two _ _))) ?_)
      rw [totalDegree_one]
      norm_num

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount smallSlack ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice2 hQIndep)

namespace ExtendedRelationEvaluation

section Hom
variable {ι : Type} {s : ℕ}

theorem aeval_monomial_mul_pow_weight2 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
        aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem homogenize_eq_sum_rename_mul_pow {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    weightedHomogenize2 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X
          (pairGradingTwist : ExtendedIndex2 ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold weightedHomogenize2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem aeval_homogenize_of_scaled_vars {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : ExtendedIndex2 ι Unit s → A) (y : ι → A)
    (hx : ∀ i, x (Sum.inl i) = y i * x pairGradingTwist ^ w i)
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

def trivialAbelianVariety (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    ExtendedIndex2 ι Unit s → F :=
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
    aeval (trivialAbelianVariety (s := s) n k q J τ z u c)
        (weightedHomogenize2 (s := s) (ackermannBound2 n k τ) (relationWeightSup n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ relationWeightSup n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound2 n k τ) a) ha
  rw [aeval_homogenize_of_scaled_vars (ackermannBound2 n k τ) (relationWeightSup n k τ ρ i) (ρ i) _ (fun l => (z l : F))
      (scaled_point_inl n k q J τ z u c) hE,
    aeval_coe_eq_coe_eval, hρ i]
  simp

theorem aeval_slot_product_relation_zero {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (trivialAbelianVariety (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (hQBound8 j () 0) * X (hQBound8 j () 1) :
          MvPolynomial (ExtendedIndex2 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [trivialAbelianVariety, extendedNumerator, extendedDenominatorExponent, hQBound8]
  field_simp
  ring

theorem aeval_slot_unit_relation_zero {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (trivialAbelianVariety (s := s) n k q J τ z u c)
      (X (hQBound8 j () 2) * X pairGradingTwist + X (hQBound8 j () 3) * X (hQBound8 j () 0) - 1 :
          MvPolynomial (ExtendedIndex2 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, scaled_point_homogenizing_coord]
  simp [trivialAbelianVariety, extendedNumerator, extendedDenominatorExponent, hQBound8]
  field_simp
  ring

end Field

end ExtendedRelationEvaluation

open ExtendedRelationEvaluation in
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
  · simp only [unitSlotIndex, stageChoice2, hj, ↓reduceDIte]
    rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.E.PositivelyHomogeneous (stageCount ackermannBound2)

namespace MappedRelationWeights

theorem hLamSqBound {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound2 stageCount
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem weight_le_bound_mul_exponent_sum {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end MappedRelationWeights

open MappedRelationWeights in
theorem mapped_relation_degree_weight_bounds : mappedRelationDegreeWeightBounds := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ hRho i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (hRho i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound2 n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (ackermannBound2 n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          weight_le_bound_mul_exponent_sum _ _ (hLamSqBound n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (hRho i))
      _ = (n + 1) * k ^ 3 := by ring

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

namespace ArithmeticCore.NumberFields.PositivelyHomogeneous

theorem hProdWeight2 : ExtendedSetup := extended_setup_of_bounds house_and_log_norm_laws weighted_degree_rules_holds selected_product_and_level_bounds_holds

theorem hHeightEstimates : ExtendedRelationBoundsAndVanishing := extended_relation_bounds_and_vanishing extended_relations_degree_height_bound extended_relations_vanish

theorem extended_relations_map_and_bounds : ExtendedRelationMapAndBounds := extended_relation_map_and_bounds mapLattice mapped_relation_degree_weight_bounds

end ArithmeticCore.NumberFields.PositivelyHomogeneous
