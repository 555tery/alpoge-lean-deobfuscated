/- Reading edition
Shows that explicit parameter choices satisfy the scale hypotheses under growth conditions
on t and J, and produces a frobenius data system with prescribed sizes and constant.
-/

import P.Arithmetic.S.ScaleMomentBounds
import P.Arithmetic.C.CenteredCertificateToCoordinateApprox
import P.Arithmetic.C.CoordinateUpdateReductionProof
import P.Arithmetic.P.PrimeFrameProperties
import P.Arithmetic.G.GoodSystemAssembly
import P.Arithmetic.F.FiberGramCoordinateUpdateBounds
import P.Arithmetic.P.PrimeSelectionInPowerIntervals

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.scaleParams
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

theorem scale_hypotheses_of_bounds {M n : ℕ} {c₀ J t : ℝ} (hM : c₀ ≤ M) (hT : 10 ^ 6 * ((hWMeasurable M n : ℝ) + 1) ^ 3 ≤ t)
    (hK : t ^ combinedParameterBound M n ≤ J) (hLogBound28 : Real.log J ≤ t) :
    ContainsSpecialLinear2 n (exponentialParameterOffset M n) (parameterProductMaximum M n) c₀ J t ∧ ∀ k ≤ combinedParameterBound M n, t ^ k ≤ J := by
  have m0 : (0 : ℝ) ≤ hWMeasurable M n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ hWMeasurable M n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have hMLeMax : (M : ℝ) ≤ hWMeasurable M n := Nat.cast_le.2 (le_max_right _ _)
  have hLeCube : (hWMeasurable M n : ℝ) + 1 ≤ ((hWMeasurable M n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((hWMeasurable M n : ℝ) + 1) ≤ t := by linarith
  have hTwentyLe : (20 : ℝ) ≤ t := by linarith
  have scale2 : ∀ k ≤ combinedParameterBound M n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hC : t ^ parameterProductMaximum M n ≤ J := scale2 _ (by unfold combinedParameterBound; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hLeT : (parameterProductMaximum M n : ℝ) ≤ t :=
    calc (parameterProductMaximum M n : ℝ) ≤ parameterProductMaximum M n * Real.log t := le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ parameterProductMaximum M n) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := hLogBound28
  have pos : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨⟨hLogBound28, hTwentyLe.trans (by simpa using scale2 1 (by unfold combinedParameterBound; omega)), by unfold exponentialParameterOffset; omega,
    ⟨hLeT, by linarith, by nlinarith⟩, hC, scale2 _ (by unfold combinedParameterBound; omega)⟩, scale2⟩

theorem exists_frobenius_data_with_prescribed_sizes {A : ArithmeticModel} (d : DegreeTheory A) {c₀ : ℝ} {M n : ℕ} {J t : ℝ} (hc : d.DegreeEstimates c₀) (hM : c₀ ≤ M)
    (hT : 10 ^ 6 * ((hWMeasurable M n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ combinedParameterBound M n ≤ J) (hLogBound28 : Real.log J ≤ t) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) (card : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3) :
    ∃ S : FrobeniusData d n, ParameterSet S (exponentialParameterOffset M n) J t ∧ ContainsSpecialLinear2 n (exponentialParameterOffset M n) (parameterProductMaximum M n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = c₀ := by
  obtain ⟨hB, scale2⟩ := scale_hypotheses_of_bounds hM hT hK hLogBound28
  have m1 : n ≤ hWMeasurable M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have hTenLe : 10 ≤ hWMeasurable M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have hTwoLe : (2 : ℝ) ≤ (hWMeasurable M n : ℝ) := by exact_mod_cast (show 2 ≤ hWMeasurable M n by omega)
  have hC0Le : c₀ ≤ (hWMeasurable M n : ℝ) := hM.trans (Nat.cast_le.2 (le_max_right _ _))
  have hTwentyLe : (20 : ℝ) ≤ t := by linarith [hB.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have lifts := ArithmeticCore.Scales.prime_combination_lifts_of_params d hc (b := exponentialParameterOffset M n) (c := hEq7 n) le_rfl m1 hTenLe hTwoLe hC0Le le_rfl le_rfl hT
    (scale2 _ (by unfold combinedParameterBound; omega)) hLogBound28
  have small : 3 * etaOfScale t < 1 - 1 / 2 := by
    have : etaOfScale t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTwentyLe) 2
    linarith
  obtain ⟨ζ, ζ', hZeta, hZetaSpec⟩ := scale_estimates_of_approx_property (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.twenty_le_b])
    (by linarith) small (scale2 _ (by unfold combinedParameterBound; omega)) (by linarith [hB.powerBound3]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := Setup2.exists_frobeniusData_of_ingredients (ArithmeticCore.E.Setup2.isWindowWeight.interval_selection_of_prime_count ArithmeticCore.E.Setup2.isWindowWeight.prime_count_lower_bound)
    (Setup2.coordinateApprox_of_certificate Setup2.centeredCoordinateCertificates_holds) (Setup2.updateGramBound_of_fiberEstimate ArithmeticCore.E.Setup2.fiber_identity_gram_estimate) Setup2.primeIntervalLocalLaws_holds Setup2.MomentComparison.scaleMomentBounds_holds
    ⟨exponentialParameterOffset M n, parameterProductMaximum M n, c₀, J, t, hc, hB, ζ, ζ', hZeta, hZetaSpec⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes, e⟩

end ArithmeticCore.E.scaleParams
