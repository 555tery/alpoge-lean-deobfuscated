/- Reading edition
Combines analytic, lattice and arithmetic hypotheses with height invariance and a bound on
cubic root data to derive the explicit isogeny height bound.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.E.ExplicitIsogenyOrderConstants
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.C.CyclicIsogenyPeriodFramework
import P.AdditionalResults.W.WeierstrassUniformizationAndIsogenies

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.IsogenyHeightAssembly

noncomputable section

def BoundedDegreePeriodData : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), HasLegendreParameter W l → HasStableCyclicSubgroup W N → 1 ≤ N →
      ∃ (ι : AlgebraicClosure K →+* ℂ) (Λ : PeriodData (ι l)), Λ.N = N ∧
        ∃ (K1 : Type) (_ : Field K1) (_ : NumberField K1) (embed11 : K1 →+* ℂ) (l1 : K1)
          (r : Fin 3 → K1), embed11 l1 = ι l ∧
          Λ.toPoint2 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (embed11 (r i))) ∧
          Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K

def AffineHeightEmbeddingInvariant2 : Prop :=
  ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (φ : F →+* E) (x : F),
    affineHeight2 (φ x) = affineHeight2 x

def CubicRootDataHeightBound : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.toPoint2 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
      Height.logHeight (coefficientVector4 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤
        3 * affineHeight2 l1 + 13 * Real.log (Λ.N : ℝ) + 143 / 10

def IntermediateBoundFromPeriodData : Prop := analyticDimensionBound → MultiplicityDegreeBound → U.IsogenyStatement → BoundedDegreePeriodData → AffineHeightEmbeddingInvariant2 → CubicRootDataHeightBound → ImplicitIsogenyDegreeBound

def ExplicitBoundFromIntermediate : Prop := ForwardStep → ImplicitIsogenyDegreeBound → uniformCountingBound → LogSixMulPowerBound → ExplicitIsogenyHeightBound

def ExplicitBoundFromAllInputs : Prop :=
  analyticDimensionBound → MultiplicityDegreeBound → U.IsogenyStatement → BoundedDegreePeriodData → AffineHeightEmbeddingInvariant2 → CubicRootDataHeightBound → ForwardStep → uniformCountingBound → LogSixMulPowerBound → ExplicitIsogenyHeightBound

open IntermediateField in
theorem affine_height_nonneg2 {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ affineHeight2 x := by
  unfold affineHeight2 NumberField.absLogHeight₁ NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.log_nonneg (Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity))
  · simp

theorem one_lt_log_six : (1 : ℝ) < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem intermediate_bound_of_period_data : IntermediateBoundFromPeriodData := by
  intro exists_polynomial_with_bounds hAssembled hUAux hLiftExists hAffineHeightMap hHeightBound K _ _ W _ N l hPointwise hExpFactor hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, hLambda, K1, _, _, embed11, l1, r, hLiftEq, hg, hFinrankBound⟩ := hLiftExists K W N l hPointwise hst hN
  have hAffineHeightEq : affineHeight2 l1 = affineHeight2 l := by
    rw [← hAffineHeightMap K1 ℂ embed11 l1, hLiftEq, hAffineHeightMap _ ℂ ι l]
  have hnn : 0 ≤ affineHeight2 l := affine_height_nonneg2 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have hFinrankRealLe : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast hFinrankBound
  have hOneLeNReal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLogNNonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hOneLeNReal
  have hLogSixMulN : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have hHeightAux := one_lt_log_six
  have hH : 26 ≤ 3 * affineHeight2 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [hLogSixMulN]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * affineHeight2 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (isogenyHeightScale (Module.finrank ℚ K) (affineHeight2 l) N : ℝ) := Nat.le_ceil _
  have hProjectiveHeightEq : projective_height_properties l1 Λ.N = 3 * affineHeight2 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [projective_height_properties, hAffineHeightEq, hLambda]
  generalize hℓ : isogenyHeightScale (Module.finrank ℚ K) (affineHeight2 l) N = ℓ at hceil ⊢
  have hEllLargeReal : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have hEllLarge : 46000 ≤ ℓ := by exact_mod_cast hEllLargeReal
  have hScaledHeightLeEll : 1000 * (Module.finrank ℚ K1 : ℝ) * projective_height_properties l1 Λ.N ≤ ℓ := by
    rw [hProjectiveHeightEq]; nlinarith
  have hNormalizedLogHeightLe : Height.logHeight (coefficientVector4 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ projective_height_properties l1 Λ.N := by
    have := hHeightBound (ι l) Λ K1 embed11 l1 r hLiftEq hg
    rw [hProjectiveHeightEq]; rw [hLambda, hAffineHeightEq] at this
    rw [hLogSixMulN]; linarith
  obtain ⟨F, hF0, hFDegree, hFBound⟩ := exists_polynomial_with_bounds (ι l) Λ ℓ K1 embed11 l1 r hLiftEq hg hNormalizedLogHeightLe hScaledHeightLeEll hEllLarge
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have hMapFNeZero : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have hMapFDegreeLt : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < leftKer ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (hFDegree i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have hLatticeMultiplierInt : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra hNonzero
    exact hExpFactor (hUAux K W l hPointwise ι Λ.L1 Λ.eval_L1 β hβ fun n hn => hNonzero ⟨n, hn⟩)
  have hDataZ := hAssembled (ι l) Λ (leftKer ℓ) (Compat ℓ) (multiplicity_threshold_lt_order ℓ (by omega)) _ hMapFNeZero hMapFDegreeLt hFBound hLatticeMultiplierInt
  rw [hLambda] at hDataZ
  exact hDataZ.trans (projectorPairDet_pow_le ℓ (by omega))

theorem explicit_bound_of_intermediate : ExplicitBoundFromIntermediate := fun hS hI hL hB => hS hI hL hB

theorem explicit_bound_of_all_inputs : ExplicitBoundFromAllInputs := fun hA hDataZ hU hL hH hR hS hAuxInput hFinalInput =>
  explicit_bound_of_intermediate hS (intermediate_bound_of_period_data hA hDataZ hU hL hH hR) hAuxInput hFinalInput

end

end CyclicIsogenyBounds.PeriodMethod.IsogenyHeightAssembly
