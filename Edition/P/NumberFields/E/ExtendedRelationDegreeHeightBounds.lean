/- Reading edition
Proves vanishing and nonnegativity of log house for small elements, lemmas on complemented
exponents in homogenization, and coefficient bounds in {0, ±1} for quadratic relations,
then combines them into degree and height bounds for extended relations.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount ackermannBound2 hSecondCoord weightDenominator)

namespace Proof5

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

theorem hLamSqBound (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2 := by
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
    (h : extendExponent2 (s := s) a (E - Finsupp.weight w a) = extendExponent2 (s := s) b (E - Finsupp.weight w b)) : a = b := by
  ext l
  rw [← extend_exponent_inl (s := s) a (E - Finsupp.weight w a) l, h, extend_exponent_inl]

theorem homogenized_coeff_eq_or_zero {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) (b : ExtendedIndex2 ι Unit s →₀ ℕ) :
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
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨ (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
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
  rw [X_mul_X_eq_monomial, X_mul_X_eq_monomial, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial, coeff_monomial,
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
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) : hasDegreeAndHeightBound K Q J P := by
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

end Proof5

open Proof5 in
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
      refine degree_height_bound_of_signed_coeffs _ _ _ _ hK hJ' ?_ (coeff_X_sub_mul_zero_or_unit_sign _ _ _ (by simp [hQBound8]) (by simp [hQBound8]))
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
