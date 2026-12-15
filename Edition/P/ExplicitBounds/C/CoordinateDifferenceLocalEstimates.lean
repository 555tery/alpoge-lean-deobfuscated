/- Reading edition
Specializes a linear form estimate to coordinates and their differences, then combines
local bounds with radical and pair model hypotheses.
-/

import P.ExplicitBounds.T.TowerCountingReductionFramework
import P.ExplicitBounds.R.RationalPlaceComparisons
import P.ExplicitBounds.S.SegmentValuationBound

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.TowerConstants2.ScaledIntegralityReduction
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity MvPolynomial ArithmeticCore.V.ArithmeticRigidity.Interpolation

theorem sum_single_mul_X_eq_X {d : ℕ} (a : Fin d) :
    (∑ b, C ((Pi.single a (1 : ℤ) : Fin d → ℤ) b) * X b : MvPolynomial (Fin d) ℤ) = X a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, map_one, one_mul]

theorem coordinate_bound_of_linear_forms {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ} (h : ControlsLinearForms B 1 ξ)
    (a : Fin d) :
    ControlsRootDerivative B ξ (X a) := by
  have hd := h.2 (Pi.single a 1) fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Pi.single_eq_of_ne hb]
  rwa [sum_single_mul_X_eq_X] at hd

theorem difference_bound_of_linear_forms {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ}
    (h : ControlsLinearForms B 1 ξ)
    {a b : Fin d} (hab : a ≠ b) : ControlsRootDerivative B ξ (X a - X b) := by
  have hd := h.2 (Pi.single a 1 - Pi.single b 1) fun c => by
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    · norm_num
    · norm_num
    · norm_num
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sum_single_mul_X_eq_X] at hd
  exact hd

theorem padic_norm_mul_prime_le_one {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : padicNorm p x < 1) :
    padicNorm p x * p ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h ⊢
  have hWitness : -padicValRat p x < 0 := (zpow_lt_one_iff_right₀ hp1).1 h
  calc (p : ℚ) ^ (-padicValRat p x) * p = (p : ℚ) ^ (-padicValRat p x + 1) :=
        (zpow_add_one₀ (by positivity) _).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)

end ArithBounds.CountingFieldsBounds2.TowerConstants2.ScaledIntegralityReduction

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity _root_.NumberField MvPolynomial
    ArithmeticCore.V.ArithmeticRigidity.Interpolation
  CountingFieldsBounds2.TowerConstants2.ScaledIntegralityReduction

theorem pair_estimate_of_components : ScaledIntegralityReduction := by
  intro hFinitePlaceData radical hPairModel strict B d m F Φ _ _ τ z R e v a ξ hBBound hDL hinj hint hMemRadical he hWitness hIdealEq
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at hWitness
  have hBetaEqAeval : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← hBetaEqAeval]
  have hB0 : 0 < B := lt_of_lt_of_le a.pos hBBound
  have hBLeSquare : B ≤ B * B := Nat.le_mul_self B
  obtain ⟨placePrime, placeExponent, hw, -⟩ := hFinitePlaceData F
  apply FieldCounting.PlaceIntegrality.isIntegral_of_place_le_one
  intro w
  obtain ⟨hn, hPadicRestriction, -, -⟩ := hw w
  obtain ⟨p, hPlacePrimeEq⟩ : ∃ p, placePrime w = p := ⟨_, rfl⟩
  rw [hPlacePrimeEq] at hPadicRestriction
  have := Fact.mk p.2
  have hNatNormLeOne : ∀ k : ℕ, w (k : F) ≤ 1 := fun k =>
    by simpa using FieldCounting.PlaceIntegrality.place_rat_le_one (F := F) hPadicRestriction
         (padicNorm.of_nat (p := (p : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (B * B).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (hPairModel B hB0).2 F w.1 hw1
    have hRatNormEqPadicPow : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ placeExponent w := hPadicRestriction
    have hΛ : ∀ i, w.1 (segmentPoint (constraintCoeffs z) (coefficientVariation z β) (ξ i)) ≤
        ((1 : ℚ) : ℝ) ^ placeExponent w * w.1 (aeval (constraintCoeffs z) (ξ i)) := by
      intro i
      rw [he, hWitness]
      have h := hIdealEq i p p.2
      rw [if_pos (Or.inl hA)] at h
      exact CountingFieldsBounds2.Interpolation.segmentValuationBound.abs_segmentPoint_le_of_padic w.1
          hRatNormEqPadicPow e v (ξ i) zero_le_one h
    have hs := ScaledIntegralityReduction.coordinate_bound_of_linear_forms hDL a F w.1 _ _ z β 1 hT hinj (by positivity) hΛ
      (by rw [one_mul, aeval_X]; exact FieldCounting.PlaceIntegrality.finite_place_le_one_of_is_integral3 (hint a) w)
    rw [one_mul, CountingFieldsBounds2.Interpolation.segmentValuationBound.segmentPoint_X, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := CountingFieldsBounds2.Interpolation.segmentValuationBound.factorial_pow_dvd_factorial_mul B B
    have heq : ((B * B).factorial : F) * β a = (c : F) * ((B.factorial : F) ^ B * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (hNatNormLeOne c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have hpNotDvdM : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have hpNotDvdFactorial : ¬ (p : ℕ) ∣ (B * B).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using FieldCounting.PlaceIntegrality.place_rat_lt_one (F := F) hPadicRestriction hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have hPlaceAboveP : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 →
      w' ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← hBetaEqAeval]
    obtain ⟨hn', hOtherPadicRestriction, -, -⟩ := hw w'
    have hq' : placePrime w' = p := by
      by_contra hNonzero
      have := Fact.mk (placePrime w').2
      have h1 := hOtherPadicRestriction ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => hNonzero (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at hOtherPadicRestriction
    have hPlaceExponentNeZero : placeExponent w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ placeExponent w' := hOtherPadicRestriction
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have hFactorialDivisorUnit : ∀ k : ℕ, k ∣ (B * B).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => hpNotDvdFactorial (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ B * B → w'.1 (k : F) = 1 := fun k hk hkLeSquare =>
      hFactorialDivisorUnit k (Nat.dvd_factorial hk hkLeSquare)
    have hPlaceModel : ShiftChainCondition w'.1 B 1 := by
      have hT := (hPairModel B hB0).2 F w'.1 hw1
      rwa [hFactorialDivisorUnit _ (Nat.factorial_dvd_factorial hBLeSquare)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ placeExponent w' with hLambdaDef
    have hLambdaPos : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ i, w'.1 (segmentPoint (constraintCoeffs z) (coefficientVariation z β) (ξ i)) ≤
        Λ * w'.1 (aeval (constraintCoeffs z) (ξ i)) := by
      intro i
      rw [he, hWitness]
      have h := hIdealEq i p p.2
      refine CountingFieldsBounds2.Interpolation.segmentValuationBound.abs_segmentPoint_le_of_padic w'.1 hv' e v (ξ i)
          (by positivity) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
      split_ifs
      · exact_mod_cast p.2.one_lt.le
      · exact le_rfl
    have hdiff : ∀ a₁ b₁, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
      intro a₁ b₁
      by_cases hab : a₁ = b₁
      · subst hab
        simp
      have hz : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
      have hs := ScaledIntegralityReduction.difference_bound_of_linear_forms hDL hab F w'.1 1 Λ z β (z a₁ - z b₁)⁻¹ hPlaceModel hinj
          hLambdaPos.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, CountingFieldsBounds2.Interpolation.segmentValuationBound.segmentPoint_X_sub_X, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := CountingFieldsBounds2.Interpolation.segmentValuationBound.isIntegral_constraintCoeffs z hint i
        rwa [he] at h
      have h := FieldCounting.PlaceIntegrality.finite_place_le_one_of_is_integral3 hc w'
      rw [hOtherPadicRestriction] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) hPlaceExponentNeZero).1 h
    have hCoordNormLeOne : ∀ i, w'.1 (coefficientVariation z β i) ≤ 1 := by
      intro i
      rw [hWitness]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have hPadicNormLeOne : padicNorm (p : ℕ) (v i) ≤ 1 := by
        obtain ⟨j, hj⟩ := hDL.1 i
        have h := hIdealEq j p p.2
        rw [hj, CountingFieldsBounds2.Interpolation.segmentValuationBound.segmentPoint_X, aeval_X] at h
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · rw [if_pos (Or.inr h1), h1] at h
          simpa using h
        · rw [if_neg (fun h2 => h2.elim hA h1)] at h
          exact h.trans (ScaledIntegralityReduction.padic_norm_mul_prime_le_one (lt_of_le_of_ne (he1 i) h1))
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast hPadicNormLeOne)
    have hOneLtLambda : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) hPlaceExponentNeZero
    have hlt := strict F w'.1 d Λ z β hw1 hOneLtLambda
        (fun k hk hkLeBound => hunit k hk ((hkLeBound.trans hBBound).trans hBLeSquare))
      (fun b => FieldCounting.PlaceIntegrality.finite_place_le_one_of_is_integral3 (hint b) w') hCoordNormLeOne hdiff a
    have hPrimeNormEqInv : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := hOtherPadicRestriction ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [hLambdaDef]
      simpa using h
    rw [map_mul, hPrimeNormEqInv]
    exact (inv_mul_lt_iff₀ hLambdaPos).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R hMemRadical p.2 hpNotDvdM hPlaceAboveP w hwp
  rw [← hBetaEqAeval] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (hNatNormLeOne _)).trans hle

end ArithBounds.CountingFieldsBounds2.TowerConstants2
