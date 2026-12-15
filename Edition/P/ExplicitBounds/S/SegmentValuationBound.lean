/- Reading edition
Relates directional derivative evaluations at rational points to field casts and p-adic
norms, bounds simple test polynomials, proves integrality of constraint coefficients, and
assembles the segment valuation statement.
-/

import P.Vojta.R.RootVariationAndRigidityEstimates
import P.Vojta.G.GrowthIterationAndJumpClosurePart2
import P.ExplicitBounds.R.RationalPlaceComparisons

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace Interpolation
open ArithmeticCore.V.ArithmeticRigidity.Interpolation
namespace segmentValuationBound
open _root_.NumberField MvPolynomial ArithmeticCore.V.Vojta

section Algebra
variable {F : Type} [Field F] [CharZero F]

theorem aeval_ratCast {ι : Type} (e : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (fun i => (e i : F)) f = ((aeval e f : ℚ) : F) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem segmentPoint_ratCast {ι : Type} [Fintype ι] (e v : ι → ℚ) (f : MvPolynomial ι ℤ) :
    segmentPoint (fun i => (e i : F)) (fun i => (v i : F)) f = ((segmentPoint e v f : ℚ) : F) := by
  simp only [segmentPoint, aeval_ratCast, Rat.cast_sum, Rat.cast_mul]

theorem abs_segmentPoint_le_of_padic (w : AbsoluteValue F ℝ) {p n : ℕ}
    (hValEq14 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n) {ι : Type} [Fintype ι] (e v : ι → ℚ)
    (f : MvPolynomial ι ℤ) {c : ℚ} (hc : 0 ≤ c)
        (h : padicNorm p (segmentPoint e v f) ≤ padicNorm p (aeval e f) * c) :
    w (segmentPoint (fun i => (e i : F)) (fun i => (v i : F)) f) ≤ (c : ℝ) ^ n * w
        (aeval (fun i => (e i : F)) f) := by
  rw [segmentPoint_ratCast, aeval_ratCast, hValEq14, hValEq14, ← mul_pow]
  refine pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) ?_ n
  rw [mul_comm]
  exact_mod_cast h

end Algebra

theorem segmentPoint_X {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a : ι) : segmentPoint y u
    (X a) = u a := by
  classical
  simp [segmentPoint, pderiv_X, Pi.single_apply]

theorem segmentPoint_X_sub_X {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a b : ι) :
    segmentPoint y u (X a - X b) = u a - u b := by
  rw [← segmentPoint_X y u a, ← segmentPoint_X y u b]
  simp only [segmentPoint, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem segmentPoint_one_add_X {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (i : ι) :
    segmentPoint y u (C 1 + X i) = u i := by
  rw [← segmentPoint_X y u i]
  simp only [segmentPoint, map_add, pderiv_C, zero_add]

theorem bounded_mono3 (additionLawsExistIff : PolynomialBoundProperties) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (additionLawsExistIff σ σ g g' P P).1 h hP

theorem bounded_X (additionLawsExistIff : PolynomialBoundProperties) {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (additionLawsExistIff σ σ 0 0 0 0).2.2.1 i

theorem bounded_X_sub_X (additionLawsExistIff : PolynomialBoundProperties) {σ : Type} (i j : σ) : Bounded2 2
    (X i - X j : MvPolynomial σ ℤ) := by
  rw [sub_eq_add_neg]
  exact (additionLawsExistIff σ σ 1 1 (X i) (-X j)).2.2.2.2.2.1 (bounded_X additionLawsExistIff i)
      ((additionLawsExistIff σ σ 1 1 (X j) 0).2.2.2.2.1 (bounded_X additionLawsExistIff j))

theorem bounded_one_add_X (additionLawsExistIff : PolynomialBoundProperties) {σ : Type} (i : σ) : Bounded2 2
    (C 1 + X i : MvPolynomial σ ℤ) :=
  (additionLawsExistIff σ σ 1 1 (C 1) (X i)).2.2.2.2.2.1 ((additionLawsExistIff σ σ 1 1 0 0).2.2.2.1 1 (by norm_num))
      (bounded_X additionLawsExistIff i)

theorem apply_add_two_and_sq_le_lift {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : G (g + 2) ≤ G' g ∧ G (g + 2) * G
    (g + 2) ≤ G' g := by
  have h1 : g + 2 ≤ G^[1] g := by simpa using h.1.add_two_le_apply g
  have h2 : G (g + 2) ≤ G^[2] g := h.1.apply_le_of_bound h1
  exact ⟨h.le h2 (by norm_num), h.le (h.1.mul_le_iterate_succ h2 h2) (by norm_num)⟩

theorem factorial_pow_dvd_factorial_mul (B : ℕ) : ∀ k : ℕ, B.factorial ^ k ∣ (k * B).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, add_one_mul]
    exact (mul_dvd_mul_right (factorial_pow_dvd_factorial_mul B k) _).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem isIntegral_constraintCoeffs {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (hz : ∀ b, IsIntegral ℤ (z b)) (i : Fin d) :
    IsIntegral ℤ (Interpolation.constraintCoeffs z i) := by
  have h : (∏ a, (Polynomial.X - Polynomial.C (z a))) =
      (∏ a, (Polynomial.X - Polynomial.C (⟨z a, hz a⟩ : integralClosure ℤ F))).map
        (algebraMap (integralClosure ℤ F) F) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] <;> rfl
  rw [Interpolation.constraintCoeffs, h, Polynomial.coeff_map]
  exact (Polynomial.coeff _ _ : integralClosure ℤ F).2

end ArithBounds.CountingFieldsBounds2.Interpolation.segmentValuationBound

namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace Interpolation
open ArithmeticCore.V.ArithmeticRigidity.Interpolation
open _root_.NumberField MvPolynomial ArithmeticCore.V.Vojta
    ArithBounds.CountingFieldsBounds2.Interpolation.segmentValuationBound

theorem segment_valuation_holds : Interpolation.segmentValuationBound := by
  intro additionLawsExistIff hCond radical hValProp strict G G' hG speed g d m F _ _ τ z R e v a hRel hinj hint
      hRadical3 he hWitness hIdealEq3
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at hWitness
  have hBetaEqAeval : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← hBetaEqAeval]
  obtain ⟨hLeftBound, hRightBound⟩ := apply_add_two_and_sq_le_lift hG g
  have hAddLeG : g + 2 + 2 ≤ G (g + 2) := hG.1.add_two_le_apply _
  have hB0 : 0 < G (g + 2) := by omega
  obtain ⟨placePrime, placeExponent, hw, -⟩ := hCond F
  apply FieldCounting.PlaceIntegrality.isIntegral_of_place_le_one
  intro w
  obtain ⟨hn, hValEq14, -, -⟩ := hw w
  obtain ⟨p, hPlacePrimeEq⟩ : ∃ p, placePrime w = p := ⟨_, rfl⟩
  rw [hPlacePrimeEq] at hValEq14
  have := Fact.mk p.2
  have hwNatLeOne : ∀ k : ℕ, w (k : F) ≤ 1 := fun k => by
    simpa using FieldCounting.PlaceIntegrality.place_rat_le_one (F := F) hValEq14 (padicNorm.of_nat (p := (p
        : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (G' g).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (hValProp _ hB0).2 F w.1 hw1
    have hRatNormEqPadicPow : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ placeExponent w := hValEq14
    have hΛ : ∀ f, Bounded2 (G (g + 2)) f →
        w.1 (segmentPoint (Interpolation.constraintCoeffs z) (Interpolation.coefficientVariation z β) f) ≤ ((1 :
            ℚ) : ℝ) ^ placeExponent w * w.1
            (aeval (Interpolation.constraintCoeffs z) f) := by
      intro f hf
      rw [he, hWitness]
      have h := hIdealEq3 f (bounded_mono3 additionLawsExistIff hLeftBound hf) p p.2
      rw [if_pos (Or.inl hA)] at h
      exact abs_segmentPoint_le_of_padic w.1 hRatNormEqPadicPow e v f zero_le_one h
    have hs := speed (g + 2) d F w.1 _ _ z β (X a) 1 (by omega)
        (bounded_mono3 additionLawsExistIff (by omega) (bounded_X additionLawsExistIff a)) hT
      hinj (by positivity) hΛ (by rw [one_mul, aeval_X]; exact
                                    FieldCounting.PlaceIntegrality.finite_place_le_one_of_is_integral3 (hint a) w)
    rw [one_mul, segmentPoint_X, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := (factorial_pow_dvd_factorial_mul (G (g + 2)) (G (g + 2))).trans
        (Nat.factorial_dvd_factorial hRightBound)
    have heq : ((G' g).factorial : F) * β a =
        (c : F) * (((G (g + 2)).factorial : F) ^ G (g + 2) * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (hwNatLeOne c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have hpNotDvdM : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have hpNotDvdFact : ¬ (p : ℕ) ∣ (G' g).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using FieldCounting.PlaceIntegrality.place_rat_lt_one (F := F) hValEq14 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have hPlaceOfLtOne : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 → w'
      ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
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
    have hDvdFactEqOne : ∀ k : ℕ, k ∣ (G' g).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => hpNotDvdFact (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ G' g → w'.1 (k : F) = 1 := fun k hk hkLe =>
      hDvdFactEqOne k (Nat.dvd_factorial hk hkLe)
    have hPlaceBound : Interpolation.ShiftChainCondition w'.1 (G (g + 2)) 1 := by
      have hT := (hValProp _ hB0).2 F w'.1 hw1
      rwa [hDvdFactEqOne _ (Nat.factorial_dvd_factorial hLeftBound)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ placeExponent w' with hLambdaDef
    have hLambdaPos : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ f, Bounded2 (G (g + 2)) f →
        w'.1 (segmentPoint (Interpolation.constraintCoeffs z) (Interpolation.coefficientVariation z β) f) ≤
            Λ * w'.1 (aeval (Interpolation.constraintCoeffs z) f) := by
      intro f hf
      rw [he, hWitness]
      have h := hIdealEq3 f (bounded_mono3 additionLawsExistIff hLeftBound hf) p p.2
      refine abs_segmentPoint_le_of_padic w'.1 hv' e v f (by positivity) (h.trans ?_)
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
      have hs := speed (g + 2) d F w'.1 1 Λ z β (X a₁ - X b₁) (z a₁ - z b₁)⁻¹ (by omega)
        (bounded_mono3 additionLawsExistIff (by omega) (bounded_X_sub_X additionLawsExistIff a₁ b₁)) hPlaceBound hinj hLambdaPos.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, segmentPoint_X_sub_X, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := isIntegral_constraintCoeffs z hint i
        rwa [he] at h
      have h := FieldCounting.PlaceIntegrality.finite_place_le_one_of_is_integral3 hc w'
      rw [hOtherPadicRestriction] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) hPlaceExponentNeZero).1 h
    have hValLeOne : ∀ i, w'.1 (Interpolation.coefficientVariation z β i) ≤ 1 := by
      intro i
      rw [hWitness]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have hvPadicLeOne : padicNorm (p : ℕ) (v i) ≤ 1 := by
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · have h := hIdealEq3 (X i) (bounded_mono3 additionLawsExistIff (by omega) (bounded_X additionLawsExistIff i)) p p.2
          rw [if_pos (Or.inr (by simpa using h1))] at h
          simpa [segmentPoint_X, h1] using h
        · have hlt : padicNorm (p : ℕ) (e i) < 1 := lt_of_le_of_ne (he1 i) h1
          have hPadicOneAddEqOne : padicNorm (p : ℕ) (1 + e i) = 1 := by
            rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact (ne_of_lt hlt).symm),
                padicNorm.one]
            exact max_eq_left hlt.le
          have h := hIdealEq3 (C 1 + X i)
              (bounded_mono3 additionLawsExistIff (by omega) (bounded_one_add_X additionLawsExistIff i)) p p.2
          have hAevalOneAddX : aeval e (C 1 + X i : MvPolynomial (Fin d) ℤ) = 1 + e i := by simp
          rw [hAevalOneAddX, if_pos (Or.inr hPadicOneAddEqOne), hPadicOneAddEqOne, segmentPoint_one_add_X] at h
          simpa using h
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast hvPadicLeOne)
    have hOneLtLambda : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) hPlaceExponentNeZero
    have hlt := strict F w'.1 d Λ z β hw1 hOneLtLambda (fun k hk hkLe2 => hunit k hk (by omega))
      (fun b => FieldCounting.PlaceIntegrality.finite_place_le_one_of_is_integral3 (hint b) w') hValLeOne hdiff a
    have hPrimeNormEqInv : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := hOtherPadicRestriction ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [hLambdaDef]
      simpa using h
    rw [map_mul, hPrimeNormEqInv]
    exact (inv_mul_lt_iff₀ hLambdaPos).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R hRadical3 p.2 hpNotDvdM hPlaceOfLtOne w hwp
  rw [← hBetaEqAeval] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (hwNatLeOne _)).trans hle

end ArithBounds.CountingFieldsBounds2.Interpolation
