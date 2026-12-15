/- Reading edition
Instantiates named statements by citing core lemmas, giving small-height kernel vectors
via a Siegel-type argument, valuative certificates for curve points, rational substitution
into box polynomials, and curve factor decompositions.
-/

import Mathlib
import P.AdditionalResults.A.ArithmeticAndBivariateIngredientStatements
import P.AdditionalResults.S.SiegelLemmaForCurveInterpolation
import P.AdditionalResults.B.BidegreeOfSubstitutionsAndFactors

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial Height

theorem C.siegel_small_kernel_vector : Resultant3.exists_small_height_kernel_vector := by
  intro L ι κ _ _ _ row J c hIndexJ hR hc hHeightBound
  obtain ⟨c', hc', hk, hh⟩ := exists_small_height_kernel_vector row J hIndexJ hR ⟨c, hc, hHeightBound⟩
  refine ⟨c', hc', hk, hh.trans ?_⟩
  have h1 := C.transBasis.log_factorial_le_sq3 (Fintype.card κ)
  have h0 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  linarith

theorem C.valuative_certificate_holds : Resultant3.generic_curve_height_upper_bound := by
  intro L _ _ m M U SampleDomain Z hPointProp hMassOne hU hDataZ hcard
  obtain ⟨ExponentVector, hExistsE, h⟩ := generic_curve_height_upper_bound hPointProp hU Z (fun z hz => (hDataZ z hz).1) (fun z hz => (hDataZ z hz).2) hcard
  exact ⟨ExponentVector, hExistsE, fun z hz hNormLe6 => by simpa using h z hz hNormLe6⟩

theorem C.rational_substitution_preserves_zeros : Resultant3.exists_cleared_rational_substitution := by
  intro L _ m E G B₀ B₁ bZeroPrime B₁' hG h0 h1 hAtZero hFirst
  obtain ⟨H, hH, hRealization⟩ := exists_cleared_rational_substitution hG B₀ B₁ bZeroPrime B₁' h0 h1 hAtZero hFirst
  refine ⟨H, hH, fun x y hx hy => ?_⟩
  have hNonzero : B₁.eval x ^ m * B₁'.eval y ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  show evalEval x y H = 0 ↔ evalEval (B₀.eval x / B₁.eval x) (bZeroPrime.eval y / B₁'.eval y) G = 0
  rw [hRealization x y hx hy, mul_eq_zero, or_iff_right hNonzero]

theorem C.curve_factor_decomposition : Resultant3.SupportingConditions := by
  intro L _ m thetaChar hTLeH hProduct3
  obtain ⟨⟨F, hcard, hF, -, -, hcov, hReduction⟩, ⟨S, hS, hSx⟩, -⟩ := SupportingConditions hTLeH hProduct3
  refine ⟨⟨F, hcard, fun z hz => ?_, fun SampleDomain hPointProp => ⟨(hF SampleDomain hPointProp).2.1, fun Z hDataZ h1 h2 hc =>
    hReduction SampleDomain hPointProp Z (fun z hz => hDataZ z (Finset.mem_coe.mp hz)) h1 h2 hc⟩⟩, S, hS,
    fun x hx h0 => hx (hSx x h0)⟩
  obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.mp (hcov (show z ∈ zeroLocus3 thetaChar from hz))
  exact ⟨f, hf, hzf⟩

end TwoEmbeddingInterpolation
