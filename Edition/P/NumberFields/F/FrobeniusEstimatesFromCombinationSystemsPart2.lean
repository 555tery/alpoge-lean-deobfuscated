/- Reading edition
Uses degree estimates and scale spacing bounds to derive Frobenius data with Witt
estimates from the existence of combination systems.
-/

import P.Arithmetic.L.LevelInductionLiftFamily
import P.PrimeSelection.P.PrescribedFrobeniusSizesFromLifts
import P.NumberFields.S.ScaleAssemblyFromPrimePowerLiftsPart2
import P.NumberFields.F.FrobeniusDataForPrescribedSizesPart2
import P.Arithmetic.D.DegreeEstimateConstant2000

namespace ArithmeticCore.NumberFields
open AuxiliaryTheory ArithmeticCore.E

theorem frobenius_data_of_combination_system (hScaleInput2 : combinationSystemExistence) :
    frobeniusDataWithWittEstimates := by
  intro A d n J t 𝔖 hn hT hK hJSpec h𝔖 hFamilySpec
  have hc := ArithmeticCore.E.DegreeConstants.degree_estimates_two_thousand d
  have hB := PrimeBounds.containsSpecialLinear_of_bounds hT hK (PrimeBounds.log_le_of_sqrt_bound hn hT hK hJSpec)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have hTPowLeJ : ∀ k ≤ PrimeLifting.levelParameter2 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := PrimeLifting.lift_family_of_all_levels_with_aux @PrimeLifting.all_levels_approximation d hc n J t (Q := fun p _ _ _ 𝒥 => primePowerApproximationStatement (p := p) 𝒥)
    (fun p η Λ => hScaleInput2 p (A.res p) n η Λ hn) hn hT hK hJSpec
  have hη : 3 * scaleParams.etaOfScale t < 1 - 1 / 2 := by
    have : scaleParams.etaOfScale t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, hXiSpec, hζ⟩ := scale_assembly_of_prime_power_lifts (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.twenty_le_b; omega) (by linarith) hη (hTPowLeJ _ (by unfold PrimeLifting.levelParameter2; omega))
    (by linarith [hB.powerBound3]) hlifts
  let W : scaleParams.Setup2 d n :=
    ⟨_, _, 2000, J, t, hc, hB, ζ, ζ', hXiSpec, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, hSSpec, hc₀, -, hζ', -, hκ', hLambdaSpec⟩ :=
    exists_frobenius_data_with_sizes (ArithmeticCore.E.Setup2.isWindowWeight.interval_selection_of_prime_count ArithmeticCore.E.Setup2.isWindowWeight.prime_count_lower_bound)
      (scaleParams.Setup2.coordinateApprox_of_certificate scaleParams.Setup2.centeredCoordinateCertificates_holds)
      (scaleParams.Setup2.updateGramBound_of_fiberEstimate ArithmeticCore.E.Setup2.fiber_identity_gram_estimate)
      scaleParams.Setup2.primeIntervalLocalLaws_holds scaleParams.Setup2.MomentComparison.scaleMomentBounds_holds W 𝔖 h𝔖 hFamilySpec
  refine ⟨S, hnum, by rw [hc₀]; exact hB, hSSpec, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.joinShiftedUnit P hP
  rw [hζ', hκ', hLambdaSpec]
  exact (hζ P hlo hhi).2

theorem combination_to_frobenius_reduction : combinationToFrobeniusReduction := frobenius_data_of_combination_system

end ArithmeticCore.NumberFields
