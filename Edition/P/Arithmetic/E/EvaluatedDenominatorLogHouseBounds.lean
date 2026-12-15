/- Reading edition
Bounds the logarithmic house of an evaluated denominator and constructs an algebraic
integer a with controlled logarithmic house and bounds on one plus a times the
denominator.
-/

import P.Arithmetic.W.WittChainTransferStatements
import P.Arithmetic.A.AuxiliaryPolynomialParameterBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.Vojta (Bounded2)

theorem exists_bounded_denominator_translate (additionLawsExistIff : heightScaleProperties) (cancel : largeNormTranslate) {G : ℕ → ℕ}
    (bound : Vojta.TransferCertificate.SpecializationDegreeAndLogHouseBounds G) {γ α β : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) {g B : ℕ} (hden : Bounded2 g den) (hB : 1 ≤ B) {F : Type}
        [Field F]
    [NumberField F] {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F}
    (hP : IntegralPresentationData den num g B ρ J c z τ M) (hRhoPos : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    1 ≤ J ∧ 1 ≤ ρ * J ∧ logHouse (evalParamsVars c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) ∧
      ∃ a : 𝓞 F, logHouse a ≤ J + 2 ∧ J ≤ logNorm2 (1 + a * evalParamsVars c (z ∘ Sum.inl) den) ∧
        logHouse (1 + a * evalParamsVars c (z ∘ Sum.inl) den) ≤ (G g * (g + 1) + 4) * J := by
  obtain ⟨hfE, hSL⟩ := additionLawsExistIff F
  have hl := ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds F
  have hOneLeCost : 1 ≤ fieldConstant2 F := hfE ▸ (hSL 1).1
  have hFBound4 : fieldConstant2 F ≤ ρ * J := by rw [← hfE]; exact ((hSL 1).2.2 B hB).trans hP.transferCost
  have hJNonneg : 0 < J := pos_of_mul_pos_right (by linarith) hRhoPos.le
  have hRhoJLe2 : ρ * J ≤ J / 2 := by nlinarith
  have hOneLeRhoJ : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hLeAux4 : J ≤ (g + 1) * J := by nlinarith
  have hgStep : (g : ℝ) * J ≤ (g + 1) * J := by nlinarith
  have hDBound2 : logHouse (evalParamsVars c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) :=
    ((bound γ α den g hden).2 F c ((g + 1) * J) (hJ1.trans hLeAux4)
      (fun j => (hP.small j).trans (by linarith))).2 (z ∘ Sum.inl) fun l =>
        ((hP.size (.inl l)).1.trans
          (mul_le_mul_of_nonneg_right (hP.size (.inl l)).2 hJNonneg.le)).trans hgStep
  refine ⟨hJ1, hOneLeRhoJ, hDBound2, ?_⟩
  obtain ⟨a, ha, hU⟩ := cancel F (evalParamsVars c (z ∘ Sum.inl) den) (J + 1) hP.hDenNeZero2 (by linarith)
  refine ⟨a, by linarith, by linarith, ?_⟩
  have h1 := (hl.2 1 (a * evalParamsVars c (z ∘ Sum.inl) den)).2.1
  rw [ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates.LogHouseEstimates.logHouse_one2 ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds,
    max_eq_right (hl.2 _ 0).2.2.2.1] at h1
  have h2 := (hl.2 a (evalParamsVars c (z ∘ Sum.inl) den)).1
  have h4 : ((G g : ℝ) * (g + 1) + 4) * J = G g * ((g + 1) * J) + 4 * J := by ring
  linarith

end ArithmeticCore.FixedDegree2
