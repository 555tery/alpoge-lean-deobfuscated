/- Reading edition
Derives the polynomial evaluation extension for a general grid bound from substitution
compatibility, weight estimates, and a small-point vanishing hypothesis.
-/

import P.NumberFields.W.WittPolynomialSubstitutionPropertiesPart2
import P.Arithmetic.V.VanishingPolynomialFinitenessArgument

open MvPolynomial
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ConstantTuple2

theorem grid_interpolation_of_zero_test (h₁ : GridInterpolation.EvalComposeCompatible) (h₂ : GridInterpolation.ComposeWeightBound) (h₃ : GridInterpolation.ComposeVanishingTransfer) {B : ℕ → ℕ → ℕ → ℕ}
    (exists_bounded_coeffs_det_ne_zero : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p → ∀ (N θ : ℝ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weightAtMost p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ translatedWeightAbove _ _ (integerWittPoint p _ ω) 1 θ) → Q = 0) :
    GridInterpolationBound B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn hDep hθ hN hQ hω z
  refine mem_vanishing_iff_ev_diff_eq_zero.2 fun I _ => ?_
  have hMemLevel : D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈ weightAtMost p dep (PrimeCoordinates.PrimeFieldClosure p) 1 N := mem_weightAtMost_iff.2 fun a ha =>
    (mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hQ) a ha).trans (sub_le_self _ (indexWeight_nonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈ translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p)
        (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) ω) (Ξ l)) 1 θ :=
    fun ω h => mem_weight_gt_iff.2 fun a ha => by
      have h1 := mem_weight_gt_iff.1 (diff_mem_vanishing_space I (hω ω h)) a ha
      have h2 : indexWeight p (indicatorWeight2 T) a ≤ indexWeight p 1 a := indexWeight_mono (fun l => by unfold indicatorWeight2; split_ifs <;> simp) a
      linarith
  have h0 := exists_bounded_coeffs_det_ne_zero d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn hDep hMemLevel)
    fun ω h => h₃ p _ ι dep d n Ξ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end ArithmeticCore.NumberFields.PrimeSelectionBound
