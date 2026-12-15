/- Reading edition
Relates weighted homogenization to evaluation at rescaled variables and combines Witt
coefficient identities with grading bounds to control lifted relations.
-/

import P.NumberFields.W.WittScalingAndVanishingDescent
import P.Arithmetic.F.FrobeniusLiftHomogenizationReduction
import P.Arithmetic.S.ScaledSubstitutionDegreeBounds
import P.Arithmetic.P.PivotFiltrationAndWittMulWeights

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist ackermannBound2 truncatedInversePow unitShiftedVariables dehomogenize6 pivotTailWitt scaledSubstitution special_sets_and_minimal_closure unitShiftedVariables_inl unitShiftedVariables_pivot unitShiftedVariables_slot
  truncate_truncatedInversePow
  dehomogenize_X_pivot dehomogenize_X_of_ne2 pivotTail_coeff_zero)

namespace RelationCoefficientSubstitutionLaws

variable {ι : Type} {s : ℕ}

theorem eval_scaled_eq_mul_homogenized {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S)
    (w : ι → ℕ) (E : ℕ)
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
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X,
      eval₂_monomial,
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
    have hTruncateMap : ∀ l : ι, WittVector.truncate n
        (WittVector.map (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
        (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l)) =
        WittVector.truncate n (unitShiftedVariables (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl l)) *
          WittVector.truncate n (truncatedInversePow (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n (ackermannBound2 n k τ l)) := by
      intro l
      rw [← map_mul, unitShiftedVariables_inl]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [wittVariables, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaledSubstitution, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map
          (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
          (wittRelationFamily4 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n
                (unitShiftedVariables (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl l)) *
              WittVector.truncate n (truncatedInversePow (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n (ackermannBound2 n k τ l)))
                  (ρ i) := by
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
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n))).coeff
        m = 0 := by
      intro m h
      exact WittVector.one_coeff_eq_of_pos p _ m h
    have hd : ∀ m, (1 : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n))).coeff m = 0 ∨
        (pivotTailWitt (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (pivotTail_coeff_zero p _ n)
      · exact Or.inl (h1 m h)
    have hWittMap : ∀ l : ExtendedIndex2 ι Unit s, WittVector.map (dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn).toRingHom
        (wittVariables p (fun _ : ExtendedIndex2 ι Unit s => n) (PrimeCoordinates.PrimeFieldClosure p) l) = unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n l := by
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
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd),
            AlgHom.toRingHom_eq_coe,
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
    have hc : dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn
        ((wittRelationFamily4 p n (extendedRelationPolys (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn).toRingHom
          (wittRelationFamily4 p n (extendedRelationPolys (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, witt_map_polynomial_hom]
    simp only [Function.comp_def, hWittMap]

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous.GradingFacts

namespace HomogenizedRelationExactWeights

theorem constant_witt_slot_degree_bound {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    WittAuxiliary.HasWittDegreeBound (slotGradingFiltration (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ) 0 m
      (WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
          (fun _ : ArithmeticCore.E.PositivelyHomogeneous.ExtendedIndex2 ι Unit s => n)) c) := by
  have hk : ∀ x : PrimeCoordinates.PrimeFieldClosure p, algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
      (fun _ : ArithmeticCore.E.PositivelyHomogeneous.ExtendedIndex2 ι Unit s => n)) x ∈
      (slotGradingFiltration (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact WittAuxiliary.HasWittDegreeBound.constantLift hk c

end HomogenizedRelationExactWeights

open HomogenizedRelationExactWeights in
theorem homogenized_relation_coeff_weight : HomogenizedRelationExactWeights := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply mem_scaledWeightExact_of_grading
  have key : WittAuxiliary.HasWittDegreeBound (slotGradingFiltration (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ) (E i : ℤ) j
      (wittRelationFamily4 p n (extendedRelationPolys (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [wittRelationFamily4, extendedRelationPolys, weightedHomogenize2]
    rw [← coe_eval₂Hom, map_sum]
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((constant_witt_slot_degree_bound p n k τ j _).mul (has_witt_degree_bound_prod_pow2 _ _ _ (fun v => (ArithmeticCore.E.PositivelyHomogeneous.extendedWeightNat n k τ v : ℤ))
      fun v _ => has_witt_degree_bound_witt_variables2 p _ n k τ v j)).of_eq2 ?_
    rw [zero_add, sum_support_mul_eq_weight, weight_extended_le_of_le (φ := Unit) (s := s) n k τ _ a
        (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ConstantTuple2 ConstantTuple2.CoverStage ArithmeticCore.E.PositivelyHomogeneous.FiltrationFacts
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist stageCount ackermannBound2 hSecondCoord extendedWeight HeightNormalization scaledSubstitution scaledWeightExact scaledWeightAtMost dehomogenize6 HomogenizationLaws SubstitutionLaws2 InversePowCoeffBounds WittMulSupportWeights degreeBudget2
  truncatedInversePow unitShiftedVariables)

theorem assemble_lifted_relation_bounds : RelationProductTransferReduction := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn hParam τ u p _ ρ E hτ hρ
  rintro _ ⟨B, hBMem, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (PrimeCoordinates.PrimeFieldClosure p)
  have hFamily := fun l => ArithmeticCore.E.PositivelyHomogeneous.ExtendedSetup.hLamSqBound (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 (m + 1) k τ) a ≤ E i :=
      fun i => (hρ i).2.1
  obtain ⟨dA, derivA⟩ := (hΦ ι Unit (m + 1) s k hn τ p (PrimeCoordinates.PrimeFieldClosure p) A).2.2.1 k
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (mem_weightAtMost_iff.2 fun a ha => (indexWeight_mono (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (hFamily l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha)
            (Nat.cast_nonneg _))
        simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply,
            nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := exists_triangular_factorization (r := wittRelationFamily4 p (m + 1) (extendedRelationPolys (s := s) (m + 1) k τ E ρ u))
      (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (PrimeCoordinates.PrimeFieldClosure p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have hDegreeSumLe : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      degreeBudget2 (m + 1) k := by
    have hPowLeFive : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := hPowLeFive 4 (by norm_num)
    have h3 := hPowLeFive 3 (by norm_num)
    have h4 := hPowLeFive 1 (by norm_num)
    rw [degreeBudget2, stageCount]
    nlinarith
  have hTwoKLe : 2 * k ≤ hSecondCoord k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [hSecondCoord]
    omega
  generalize scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k τ = Φ at dA derivA phi ⊢
  generalize hz : (Sum.elim (fun i => truncatedInversePow (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p)
      (m + 1) (E i))
    fun i => WittVector.map (dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) (m + 1) m.succ_pos).toRingHom
      (wittRelationFamily4 p (m + 1) (extendedRelationPolys (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRelationFamily4 p (m + 1) ρ) B) =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun i => wittVariables p (fun _ : κ ⊕ κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (.inl i) *
        wittVariables p (fun _ : κ ⊕ κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (.inr i)) B) := by
    rw [ev_map_eq, ev_map_eq]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) B
    have t := fun y => truncate_map_ev_genericWitt (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) (m + 1))
          (weightedHomogenize2 (s := s) (ackermannBound2 (m + 1) k τ) (E i) (ρ i))) :=
      WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [CoordinateFamily.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hDataZ⟩ : ∃ Z : Submodule (PrimeCoordinates.PrimeFieldClosure p)
      (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weightAtMost p _ _ (extendedWeight (m + 1) k τ) (degreeBudget2 (m + 1) k) ∧
          HeightNormalization p _ (m + 1) k hn τ (degreeBudget2 (m + 1) k) (X * Φ A) ∈
        relationSpace p _ (m + 1) (hSecondCoord k) (wittRelationFamily4 p (m + 1) (extendedRelationPolys (s := s) (m + 1) k τ E ρ u)) *
          weightAtMost p _ _ 1 (2 * (degreeBudget2 (m + 1) k : ℝ)) :=
    ⟨(weightAtMost p _ _ (extendedWeight (m + 1) k τ) (degreeBudget2 (m + 1) k) ⊓
      (relationSpace p _ (m + 1) (hSecondCoord k) (wittRelationFamily4 p (m + 1) (extendedRelationPolys (s := s) (m + 1) k τ E ρ u)) *
        weightAtMost p _ _ 1 (2 * (degreeBudget2 (m + 1) k : ℝ))).comap ({
          toFun := HeightNormalization p _ (m + 1) k hn τ (degreeBudget2 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[PrimeCoordinates.PrimeFieldClosure p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hDataZ, e]
  refine CoverStage.map_mem_of_support_monomials_mem2 _ fun a ha => ?_
  have lo := mem_weightedDegGeOne.1 (eval_pairProduct_mem_weights hBMem).1 a ha
  have hi := mem_weightAtMost_iff.1 (eval_pairProduct_mem_weights hBMem).2 a ha
  obtain ⟨N, β, a', e1, e2, hDualPairing, hFactorEq, hFactorBound, hFactorRest⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 hFactorEq).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have hMulLe := mul_le_mul_of_nonneg_left hi m0
  have hCastLe := (Nat.cast_le (α := ℝ)).2 hDegreeSumLe
  have hCubicTermNonneg : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have hMKNonneg : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 hMulLe hCastLe dA derivA hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * degreeBudget2 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ degreeBudget2 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have hNPrimeEq : (N' : ℝ) / (p : ℝ) ^ m = degreeBudget2 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have hWidthBound := dehomogenize_mem_scaledWeightAtMost e2
  have two_mul_dist_le_of_geodesics : β * Φ A ∈ weightAtMost p _ _ (extendedWeight (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
      weightAtMost_mono5 (by linarith) (mul_mem_weightAtMost hFactorBound dA)
  rw [hDataZ, e1, mul_assoc]
  refine ⟨weightAtMost_mono5 (by linarith) (mul_mem_weightAtMost (mem_scaledWeightAtMost_iff.1 hWidthBound) two_mul_dist_le_of_geodesics), ?_⟩
  rw [HeightNormalization, Nat.add_sub_cancel, hN', (law N N' _ _).1 hWidthBound (mem_scaledWeightAtMost_iff.2 two_mul_dist_le_of_geodesics),
      (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1,
      ⟨mem_weightedDegGeOne.2 fun x hx => ?_, mem_weightAtMost_iff.2 fun x hx => ?_⟩, rfl⟩
    (weightAtMost_mono5 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mul_mem_weightAtMost hFactorRest derivA)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), hDualPairing]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), hDualPairing]
    refine ((indexWeight_mono (fun l => ?_) a).trans hi).trans (by exact_mod_cast hTwoKLe)
    unfold indicatorWeight2
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end
