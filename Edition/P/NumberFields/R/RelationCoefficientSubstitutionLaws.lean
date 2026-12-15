/- Reading edition
Relates evaluation of reweighted polynomials to evaluation of their homogenization when
the homogenizing point is invertible, and proves Witt vector mapping compatibility for
relation coefficient substitution.
-/

import P.NumberFields.W.WittHomogenizationTransferStatements
import P.Arithmetic.W.WittRelationCoefficientIdentities

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist ackermannBound2 truncatedInversePow
    unitShiftedVariables dehomogenize6 pivotTailWitt scaledSubstitution special_sets_and_minimal_closure
    unitShiftedVariables_inl unitShiftedVariables_pivot unitShiftedVariables_slot truncate_truncatedInversePow
  dehomogenize_X_pivot dehomogenize_X_of_ne2 pivotTail_coeff_zero)

namespace RelationCoefficientSubstitutionLaws

variable {ι : Type} {s : ℕ}

theorem eval_scaled_eq_mul_homogenized {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S) (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) (pt : ExtendedIndex2 ι Unit s → S)
    (b : ℕ → S) (hb : ∀ k, b k * pt pairGradingTwist ^ k = 1) :
    eval₂ f (fun l => pt (Sum.inl l) * b (w l)) U = b E * eval₂ f pt (weightedHomogenize2 (s := s) w E U) := by
  classical
  have h1 : pt pairGradingTwist * b 1 = 1 := by rw [mul_comm, ← pow_one (pt pairGradingTwist), hb]
  have hu : IsUnit (pt pairGradingTwist) := ⟨⟨pt pairGradingTwist, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [weightedHomogenize2, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ E := hE a ha
  have hm : ∀ i, b (w i) ^ (a i) * pt pairGradingTwist ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt pairGradingTwist ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b E * pt pairGradingTwist ^ (E - Finsupp.weight w a) * pt pairGradingTwist ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b E * pt pairGradingTwist ^ (E - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X, eval₂_monomial,
    eval₂_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem witt_map_polynomial_hom (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    {σ τ : Type} (g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) :
    (WittVector.map (p := p) g.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map (C : K →+* MvPolynomial τ K) := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  simp only [RingHom.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact g.commutes _

end RelationCoefficientSubstitutionLaws

open RelationCoefficientSubstitutionLaws in
theorem homogenized_witt_coeff_identity : RelationCoefficientSubstitutionLaws := by
  intro ι κ _ _ n s k hn τ u p _ ρ E hE i j hj
  constructor
  · have hWittPair : ∀ x y : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply hWittPair
    have hTruncateMap : ∀ l : ι, WittVector.truncate n (WittVector.map (scaledSubstitution (s := s) (φ :=
        Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
        (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l)) =
        WittVector.truncate n (unitShiftedVariables (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl l)) *
          WittVector.truncate n (truncatedInversePow (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n
              (ackermannBound2 n k τ l)) := by
      intro l
      rw [← map_mul, unitShiftedVariables_inl]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [wittVariables, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaledSubstitution, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (scaledSubstitution (s := s) (φ :=
        Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
          (wittRelationFamily4 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n (unitShiftedVariables (s := s) (φ :=
                Unit) p (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl l)) *
              WittVector.truncate n (truncatedInversePow (s := s) (φ :=
                  Unit) p (PrimeCoordinates.PrimeFieldClosure p) n (ackermannBound2 n k τ l))) (ρ i) := by
          rw [wittRelationFamily4, eval₂_comp_left, eval₂_comp_left, witt_map_polynomial_hom]
          simp only [Function.comp_def, hTruncateMap]
      _ = WittVector.truncate n (truncatedInversePow (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n (E i)) *
            eval₂ ((WittVector.truncate n).comp (WittVector.map C))
              (⇑(WittVector.truncate n) ∘ unitShiftedVariables (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n)
              (weightedHomogenize2 (s := s) (ackermannBound2 n k τ) (E i) (ρ i)) :=
          eval_scaled_eq_mul_homogenized _ (ackermannBound2 n k τ) (E i) (ρ i) (hE i)
            (⇑(WittVector.truncate n) ∘ unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n)
            (fun levelStepCount => WittVector.truncate n (truncatedInversePow p (PrimeCoordinates.PrimeFieldClosure p) n levelStepCount))
            (fun levelStepCount => by
              simp only [Function.comp_apply, unitShiftedVariables_pivot]
              exact truncate_truncatedInversePow p n hn levelStepCount)
      _ = _ := by rw [map_mul, eval₂_comp_left]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ :
      ExtendedIndex2 ι Unit s => n))).coeff m = 0 := by
      intro m h
      exact WittVector.one_coeff_eq_of_pos p _ m h
    have hd : ∀ m, (1 : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ :
        ExtendedIndex2 ι Unit s => n))).coeff m = 0 ∨
        (pivotTailWitt (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (pivotTail_coeff_zero p _ n)
      · exact Or.inl (h1 m h)
    have hWittMap : ∀ l : ExtendedIndex2 ι Unit s, WittVector.map (dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn).toRingHom
        (wittVariables p (fun _ : ExtendedIndex2 ι Unit s => n) (PrimeCoordinates.PrimeFieldClosure p) l) =
            unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [unitShiftedVariables_inl]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [wittVariables, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact dehomogenize_X_of_ne2 _ n hn _ (fun h => by
            have := congrArg (fun v : CoordIndex (fun _ : ExtendedIndex2 ι Unit s => n) => v.1.1) h
            simp [pairGradingTwist, special_sets_and_minimal_closure] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + pivotTailWitt p (PrimeCoordinates.PrimeFieldClosure p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        simp only [wittVariables, pivotTailWitt, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact dehomogenize_X_pivot _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact dehomogenize_X_of_ne2 _ n hn _ (fun h => by
              have := congrArg (fun v : CoordIndex (fun _ : ExtendedIndex2 ι Unit s => n) => v.1.2) h
              simp [special_sets_and_minimal_closure] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [unitShiftedVariables_slot]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [wittVariables, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact dehomogenize_X_of_ne2 _ n hn _ (fun h => by
            have := congrArg (fun v : CoordIndex (fun _ : ExtendedIndex2 ι Unit s => n) => v.1.1) h
            simp [pairGradingTwist, special_sets_and_minimal_closure] at this)
        · rw [dif_neg hm, map_zero]
    have hr : wittRelationFamily4 p n (extendedRelationPolys (s := s) n k τ E ρ u) (Sum.inl i) =
        eval₂ (WittVector.map C) (wittVariables p (fun _ : ExtendedIndex2 ι Unit s => n) (PrimeCoordinates.PrimeFieldClosure p))
          (weightedHomogenize2 (s := s) (ackermannBound2 n k τ) (E i) (ρ i)) := rfl
    have hc : dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn ((wittRelationFamily4 p n (extendedRelationPolys (s :=
        s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn).toRingHom
          (wittRelationFamily4 p n (extendedRelationPolys (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, witt_map_polynomial_hom]
    simp only [Function.comp_def, hWittMap]

end ArithmeticCore.NumberFields.PositivelyHomogeneous
