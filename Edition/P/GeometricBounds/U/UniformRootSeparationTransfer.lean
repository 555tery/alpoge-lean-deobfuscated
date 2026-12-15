/- Reading edition
Combines growth-function lifting and monotonicity of polynomial root-distance bounds to
derive uniform root separation inequalities from degree-dependent radical discriminant
estimates.
-/

import P.GeometricBounds.R.RadicalSizeMahlerEstimates
import P.GeometricBounds.B.BinaryFormRootDistanceProduct
import P.GeometricBounds.B.BinaryFormShiftNormalization
import P.GeometricBounds.G.GaloisDifferenceHeightBound
import P.GeometricBounds.I.IntegerPointEstimateReduction
import P.GeometricBounds.C.ComplexRootDistanceBound
import P.GeometricBounds.R.RootSeparationViaNonarchPlaces
import P.GeometricBounds.M.MonicSeparationReduction
import P.GeometricBounds.R.RationalApproximationLowerBound
import P.GeometricBounds.B.BinaryFormRadicalReduction
import P.GeometricBounds.U.UniformAbcToThueBound
import P.GeometricBounds.H.HomogenizedRootTransform
import P.GeometricBounds.N.NonarchimedeanRootBounds
import P.GeometricBounds.D.DiscriminantRootFormula
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields
import P.GeometricBounds.H.HeightBaseChangeInvariance
import P.GeometricBounds.D.DifferentIdealDiscriminantBound
import P.GeometricBounds.G.GoodReductionFromMonicIntegrality
import P.GeometricBounds.U.UnramifiedFromSeparatedIntegralRoots
import P.GeometricBounds.R.RootHeightBoundFromValuations
import P.GeometricBounds.T.ThueToSuperellipticHeightBound
import P.AbelianHeights.R.RootDiscriminantBoundAssembly
import P.GeometricBounds.U.UniformArithmeticBoundReductions

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open NumberField Height Module Polynomial ArithmeticCore.V.Vojta
open ArithmeticModel

namespace uniform_root_separation_of_bound

lemma growth_mul_le_lift_and_one_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G g * g ≤ G' g ∧ 1 ≤ G' g := by
  obtain ⟨⟨-, hLinearGrowth⟩, CanMatch⟩ := hL
  have hPowBound8 : ∀ x : ℕ, x + 2 ≤ (x + 2) ^ (x + 2) := fun x => by
    simpa using Nat.pow_le_pow_right (show 0 < x + 2 by omega) (show 1 ≤ x + 2 by omega)
  have auxiliaryBlockCompatibility : ∀ x, x ≤ G x := fun x => le_trans (by omega) (le_trans (hPowBound8 x) (hLinearGrowth x))
  have h2 : G^[2] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun x => auxiliaryBlockCompatibility x) (by norm_num : 2 ≤ 99) g
  have hGLePow : G^[2] g = G (G g) := rfl
  have hsq : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hg := auxiliaryBlockCompatibility g
  have hB := hLinearGrowth (G g)
  have hmul : G g * g ≤ G g * G g := Nat.mul_le_mul_left _ hg
  have key : G g * g ≤ G (G g) := by nlinarith
  have one : 1 ≤ G (G g) := le_trans (Nat.one_le_two_pow.trans (by
    calc 2 ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left (by omega) _)) hB
  exact ⟨le_trans key (hGLePow ▸ h2.trans (CanMatch g)), le_trans one (hGLePow ▸ h2.trans (CanMatch g))⟩

lemma mono (hS : IntegerPolynomialSizeBounds) {f : ℤ[X]} {α β : ℂ} {ε B B' : ℝ} (hBLe2 : B ≤ B')
    (h : ‖α - β‖ ≤ B * reducedDiscriminantSize f * radical3 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * radical3 f.leadingCoeff *
        min |(f.discr : ℝ)| (radical3 f.discr * √|(f.discr : ℝ)|) *
          radical3 (f.leadingCoeff * f.discr) ^ ε) :
    ‖α - β‖ ≤ B' * reducedDiscriminantSize f * radical3 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B' * radical3 f.leadingCoeff *
        min |(f.discr : ℝ)| (radical3 f.discr * √|(f.discr : ℝ)|) *
          radical3 (f.leadingCoeff * f.discr) ^ ε := by
  have hR : 0 ≤ radical3 (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_nonneg (le_trans zero_le_one (hS.1 _).1) _
  have hrAux3 : 0 ≤ radical3 f.leadingCoeff := le_trans zero_le_one (hS.1 _).1
  have hrSpec : 0 ≤ radical3 f.discr := le_trans zero_le_one (hS.1 _).1
  have hdb : 0 ≤ reducedDiscriminantSize f :=
    le_min (abs_nonneg _) (mul_nonneg hrSpec (Real.rpow_nonneg (abs_nonneg _) _))
  have hm : 0 ≤ min |(f.discr : ℝ)| (radical3 f.discr * √|(f.discr : ℝ)|) :=
    le_min (abs_nonneg _) (mul_nonneg hrSpec (Real.sqrt_nonneg _))
  constructor
  · calc ‖α - β‖ ≤ B * reducedDiscriminantSize f * radical3 (f.leadingCoeff * f.discr) ^ ε := h.1
      _ ≤ B' * reducedDiscriminantSize f * radical3 (f.leadingCoeff * f.discr) ^ ε := by gcongr
  · calc _ ≤ _ := h.2
      _ ≤ _ := by gcongr

lemma root_difference_bounds_of_discriminant (hS : IntegerPolynomialSizeBounds) (hL : NonarchDiscrBounds) {d : ℕ} (hd : 3 ≤ d)
    {ε Reduction4 : ℝ} (hε : 0 < ε) (hReductionPos2 : 0 ≤ Reduction4) (hBc : UniformScaledRootDifferenceBound d ε Reduction4) {f : ℤ[X]}
    (hfd : f.natDegree = d) (hD : f.discr ≠ 0) {α β : ℂ} (hα : α ∈ f.rootSet ℂ)
    (hβ : β ∈ f.rootSet ℂ) :
    ‖α - β‖ ≤ Reduction4 * d * reducedDiscriminantSize f * radical3 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ Reduction4 * d * radical3 f.leadingCoeff *
        min |(f.discr : ℝ)| (radical3 f.discr * √|(f.discr : ℝ)|) *
          radical3 (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
  have hNonneg : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
  have hP1 : (0 : ℝ) < (ArithmeticModel.root_separation_upper_bound.primeFactorComplement f.discr f.leadingCoeff : ℝ) := by
    exact_mod_cast ArithmeticModel.root_separation_upper_bound.prime_factor_complement_pos _ _
  have hPowLe3 : (0 : ℝ) < (ArithmeticModel.root_separation_upper_bound.primeFactorComplement f.leadingCoeff f.discr : ℝ) := by
    exact_mod_cast ArithmeticModel.root_separation_upper_bound.prime_factor_complement_pos _ _
  have hAbsA : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast hNonneg)
  have r1 := hBc f (d * (d - 1))
    ((f.discr : ℚ) / (ArithmeticModel.root_separation_upper_bound.primeFactorComplement f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)))
    hfd hD hN
    (div_ne_zero (by exact_mod_cast hD)
      (pow_ne_zero _ (by exact_mod_cast (ArithmeticModel.root_separation_upper_bound.prime_factor_complement_pos _ _).ne')))
    (fun K _ _ γ w hγ =>
      ArithmeticModel.root_separation_upper_bound.nonarch_discr_prime_part_bound w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
    (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast hNonneg)))
    (fun K _ _ γ w hγ =>
      ArithmeticModel.root_separation_upper_bound.nonarch_discr_div_lead_sq_bound w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
  have hImageEq2 := hBc f 1 ((d : ℚ) * f.discr /
      ((f.leadingCoeff : ℚ) * (ArithmeticModel.root_separation_upper_bound.primeFactorComplement f.leadingCoeff f.discr : ℚ))) hfd hD
    one_pos
    (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
      (mul_ne_zero (by exact_mod_cast hNonneg)
        (by exact_mod_cast (ArithmeticModel.root_separation_upper_bound.prime_factor_complement_pos _ _).ne')))
    (fun K _ _ γ w hγ =>
      ArithmeticModel.root_separation_upper_bound.nonarch_scaled_discr_bound w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have hS1 := hS.1
  have hR1 : 1 ≤ radical3 (f.leadingCoeff * f.discr) := (hS1 _).1
  have hBezout2 : radical3 (f.leadingCoeff * f.discr) ^ (1 + ε) =
      radical3 (f.leadingCoeff * f.discr) * radical3 (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_one_add' (by linarith) (by linarith)
  have hRpowBound : 0 ≤ radical3 (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
  have hRA := ArithmeticModel.root_separation_upper_bound.radius_mul_eq_mul_prime_factor_complement hNonneg hD
  have hConstBound3 : radical3 (f.leadingCoeff * f.discr) =
      radical3 f.discr * ArithmeticModel.root_separation_upper_bound.primeFactorComplement f.discr f.leadingCoeff := by
    rw [mul_comm]
    exact ArithmeticModel.root_separation_upper_bound.radius_mul_eq_mul_prime_factor_complement hD hNonneg
  have hRBound3 : radical3 (f.leadingCoeff * f.discr) ≤ radical3 f.leadingCoeff * radical3 f.discr :=
    (hS1 _).2.2 _
  have hDiscrRadiusLower : 1 ≤ radical3 f.discr := (hS1 _).1
  have hLeadingCoeffRadiusLe : radical3 f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 hNonneg
  have hBasicBound : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  rw [hBezout2] at r1 r2 hImageEq2
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
    abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 hImageEq2
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
  rw [Nat.cast_one, inv_one, Real.rpow_one] at hImageEq2
  have hExp : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
  rw [hExp] at r1
  have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [← hsq] at r2
  have b1 := ArithmeticModel.root_separation_upper_bound.le_mul_of_cancel_positive_factor hReductionPos2 hRpowBound
      (by linarith) (by positivity) hP1 hBasicBound hConstBound3 r1
  have b2 := ArithmeticModel.root_separation_upper_bound.scaled_bound_of_product hReductionPos2 hRpowBound
      (Real.sqrt_nonneg _) hAbsA hBasicBound hRBound3
    (by linarith) r2
  obtain ⟨first_index_card_le_two_pow_T, first_construction_cost_le_size⟩ :=
      ArithmeticModel.root_separation_upper_bound.scaled_bound_pair hReductionPos2 hRpowBound (abs_nonneg _) hAbsA hPowLe3
    (by linarith) hLeadingCoeffRadiusLe hRA hImageEq2
  unfold reducedDiscriminantSize
  rw [hfd]
  exact ⟨ArithmeticModel.root_separation_upper_bound.le_mul_min_mul first_construction_cost_le_size b1,
      ArithmeticModel.root_separation_upper_bound.le_mul_min_mul first_index_card_le_two_pow_T b2⟩

end uniform_root_separation_of_bound

theorem uniform_root_separation_of_bound : ScaledDifferenceToRootSeparation := by
  intro G G' hLift2 hW g d third_joint_of_generation_and_bounds
  show UniformRootSeparation d (1 / ((g : ℝ) + 1)) (G' g)
  have hDBound3 := discr_root_formula
  have hS := radical_and_size_estimates hDBound3
  have relativeDegreeError := nonarch_bound_reduction hDBound3
  obtain ⟨hGEstimate3, hGOne⟩ := uniform_root_separation_of_bound.growth_mul_le_lift_and_one_le_lift hLift2 g
  have hε : (0 : ℝ) < 1 / ((g : ℝ) + 1) := by positivity
  have hBc : UniformScaledRootDifferenceBound d (1 / ((g : ℝ) + 1)) (G g) := hW g d third_joint_of_generation_and_bounds
  intro f hfd hD α hα β hβ
  rcases lt_or_ge d 3 with hd | hd
  · by_cases hDistLe5 : d = 2
    · subst hDistLe5
      exact uniform_root_separation_of_bound.mono hS (by exact_mod_cast hGOne)
        (ArithmeticModel.root_separation_upper_bound.quadratic_root_separation_bounds hDBound3 hS hfd hD hα hβ _ hε)
    · refine uniform_root_separation_of_bound.mono hS (B := 0) (Nat.cast_nonneg _) ?_
      rw [ArithmeticModel.root_separation_upper_bound.roots_eq_of_nat_degree_le_one (by omega) hα hβ]
      simp
  · have hle : (G g : ℝ) * d ≤ G' g := by
      have h1 : ((G g * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hGEstimate3
      have h2 : (d : ℝ) ≤ g := by exact_mod_cast third_joint_of_generation_and_bounds
      push_cast at h1
      nlinarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
    exact uniform_root_separation_of_bound.mono hS hle
      (uniform_root_separation_of_bound.root_difference_bounds_of_discriminant hS relativeDegreeError hd hε
          (Nat.cast_nonneg _) hBc hfd hD hα hβ)

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
