/- Reading edition
Shows that uniformly definable families of function field elements over a definable curve
family are closed under pointwise addition, multiplication, and inversion.
-/

import P.Vojta.G.GradedCoefficientRepresentationOfFunctions
noncomputable section
namespace ArithmeticCore.Vojta
namespace GradedExistence
open MvPolynomial ValuedFunctionFields
open scoped Classical

section
variable (hD : DefinableLogic) (hT : DefinableComplexFunctions) (hNatDegEq : degreeAxiomsHold) (hP : PlaneCurveCoordinateFacts) (hR : FiltrationDegreeBounds)
variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField}
include hD hT hNatDegEq hP hR

theorem definable_family_add (hC : UniformlyFilteredDefinable Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) (hψ : definableFunctionFamily Γ C ψ) :
    definableFunctionFamily Γ C fun π x => φ π x + ψ π x := by
  obtain ⟨D, initialExponent, hDeg4, hEq3⟩ := exists_common_filtration_bound hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, tensor_map_ringHom, he⟩ := hφ.1
  obtain ⟨e', hePrimeChain, heBound2⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, tensor_map_ringHom.add hePrimeChain, fun π x =>
    ((hNatDegEq ℂ _).add _ _).trans (Nat.add_le_add (he π x) (heBound2 π x))⟩, ?_⟩
  have hCLe := hC.pull (pairCoeffProj Γ)
  have hShiftChain5 : ShiftChainCondition fun p => D ((pairCoeffProj Γ).par p) := initialExponent.comp (pairCoeffProj Γ).components2
  have v1 : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x w => x.2 (true, w) := definable_family_precomp (hD.var (Γ := withNatAndVariables Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x w => x.2 (false, w) := definable_family_precomp (hD.var (Γ := withNatAndVariables Γ) fun _ => Bool × B) fun _ w => (false, w)
  have shiftedTeich : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x => x.1.2 := IsDefinableFamily.pull (hD.var _) (Hom.adjoinProj (withNatAndVariables Γ) _)
  have hMulBound6 := definablePoly_gridPoly_slice hD hP hShiftChain5 v1 true
  have hPowLe14 := definablePoly_gridPoly_slice hD hP hShiftChain5 v1 false
  have BinaryPolynomial2 := definablePoly_gridPoly_slice hD hP hShiftChain5 v2 true
  have IsGoodPlace2 := definablePoly_gridPoly_slice hD hP hShiftChain5 v2 false
  have Z := fun {r} (hr : HasDefinableBivariateEvaluation (pairCoeffContext Γ) r) => definable_aeval_eq_zero hD hT hP hCLe hr
  refine UniformlyDefinable.congr (definable_exists_ext hD (Γ := withNatAndVariables Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).rationalEval (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).rationalEval (D p.1) (fun w => v (false, w)) ∧
      ¬aeval (C p.1 x.1).z (coordinateForm (D p.1) fun m => v (true, false, m)) = 0 ∧
      ¬aeval (C p.1 x.1).z (coordinateForm (D p.1) fun m => v (false, false, m)) = 0 ∧
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, true, m)) * coordinateForm (D p.1) (fun m => v (false, false, m)) +
        coordinateForm (D p.1) (fun m => v (false, true, m)) * coordinateForm (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, false, m)) * coordinateForm (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).rationalEval p.2 x.2)
    (hD.and (definable_eq_fromCoeffs hD (hφ.pull (pairCoeffProj Γ)) hShiftChain5 v1) (hD.and (definable_eq_fromCoeffs hD (hψ.pull (pairCoeffProj Γ)) hShiftChain5 v2)
      (hD.and (hD.not (Z hPowLe14)) (hD.and (hD.not (Z IsGoodPlace2))
        (definable_ratio_eq hD hT hP hCLe (definable_bivariate_eval_add hT (definablePoly_mul hT hMulBound6 IsGoodPlace2) (definablePoly_mul hT BinaryPolynomial2 hPowLe14)) (definablePoly_mul hT hPowLe14 IsGoodPlace2)
          (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') shiftedTeich true) (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') shiftedTeich false))))))) fun p x => ?_
  show φ p.1 x.1 + ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, hOneLeZ2, topGram⟩ := exists_common_coeff_rep hR hP (hn p.1 x.1) (hDeg4 p.1 x.1) (hEq3 p.1 x.1)
    refine ⟨v, e1, e2, hOneLeZ2, topGram, ?_⟩
    rw [← h, e1, e2, PlaneCurveField.rationalEval, PlaneCurveField.rationalEval, eq_comm, div_add_div_eq_iff hOneLeZ2 topGram]
    simp only [map_add, map_mul]
  · rintro ⟨v, e1, e2, hOneLeZ2, topGram, h⟩
    rw [e1, e2, PlaneCurveField.rationalEval, PlaneCurveField.rationalEval, div_add_div_eq_iff hOneLeZ2 topGram, ← h]
    simp only [map_add, map_mul]

theorem definable_family_mul (hC : UniformlyFilteredDefinable Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) (hψ : definableFunctionFamily Γ C ψ) :
    definableFunctionFamily Γ C fun π x => φ π x * ψ π x := by
  obtain ⟨D, initialExponent, hDeg4, hEq3⟩ := exists_common_filtration_bound hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, tensor_map_ringHom, he⟩ := hφ.1
  obtain ⟨e', hePrimeChain, heBound2⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, tensor_map_ringHom.add hePrimeChain, fun π x =>
    ((hNatDegEq ℂ _).mul _ _).trans (Nat.add_le_add (he π x) (heBound2 π x))⟩, ?_⟩
  have hCLe := hC.pull (pairCoeffProj Γ)
  have hShiftChain5 : ShiftChainCondition fun p => D ((pairCoeffProj Γ).par p) := initialExponent.comp (pairCoeffProj Γ).components2
  have v1 : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x w => x.2 (true, w) := definable_family_precomp (hD.var (Γ := withNatAndVariables Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x w => x.2 (false, w) := definable_family_precomp (hD.var (Γ := withNatAndVariables Γ) fun _ => Bool × B) fun _ w => (false, w)
  have shiftedTeich : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x => x.1.2 := IsDefinableFamily.pull (hD.var _) (Hom.adjoinProj (withNatAndVariables Γ) _)
  have hMulBound6 := definablePoly_gridPoly_slice hD hP hShiftChain5 v1 true
  have hPowLe14 := definablePoly_gridPoly_slice hD hP hShiftChain5 v1 false
  have BinaryPolynomial2 := definablePoly_gridPoly_slice hD hP hShiftChain5 v2 true
  have IsGoodPlace2 := definablePoly_gridPoly_slice hD hP hShiftChain5 v2 false
  refine UniformlyDefinable.congr (definable_exists_ext hD (Γ := withNatAndVariables Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).rationalEval (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).rationalEval (D p.1) (fun w => v (false, w)) ∧
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, true, m)) * coordinateForm (D p.1) (fun m => v (false, true, m))) /
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, false, m)) * coordinateForm (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).rationalEval p.2 x.2)
    (hD.and (definable_eq_fromCoeffs hD (hφ.pull (pairCoeffProj Γ)) hShiftChain5 v1) (hD.and (definable_eq_fromCoeffs hD (hψ.pull (pairCoeffProj Γ)) hShiftChain5 v2)
        (definable_ratio_eq hD hT hP hCLe (definablePoly_mul hT hMulBound6 BinaryPolynomial2) (definablePoly_mul hT hPowLe14 IsGoodPlace2)
          (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') shiftedTeich true) (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') shiftedTeich false))))) fun p x => ?_
  show φ p.1 x.1 * ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, -, -⟩ := exists_common_coeff_rep hR hP (hn p.1 x.1) (hDeg4 p.1 x.1) (hEq3 p.1 x.1)
    refine ⟨v, e1, e2, ?_⟩
    rw [← h, e1, e2, PlaneCurveField.rationalEval, PlaneCurveField.rationalEval, div_mul_div_comm]
    simp only [map_mul]
  · rintro ⟨v, e1, e2, h⟩
    rw [e1, e2, PlaneCurveField.rationalEval, PlaneCurveField.rationalEval, div_mul_div_comm, ← h]
    simp only [map_mul]

theorem definable_family_inv (hC : UniformlyFilteredDefinable Γ C) {φ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) : definableFunctionFamily Γ C fun π x => (φ π x)⁻¹ := by
  obtain ⟨D, initialExponent, hDeg4, -⟩ := exists_common_filtration_bound hD hT hP hR hC hφ hφ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, tensor_map_ringHom, he⟩ := hφ.1
  refine ⟨⟨e, tensor_map_ringHom, fun π x => ((hNatDegEq ℂ _).inv _).trans_le (he π x)⟩, ?_⟩
  have hCLe := hC.pull (pairCoeffProj Γ)
  have hShiftChain5 : ShiftChainCondition fun p => D ((pairCoeffProj Γ).par p) := initialExponent.comp (pairCoeffProj Γ).components2
  have v1 : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x w => x.2 (true, w) := definable_family_precomp (hD.var (Γ := withNatAndVariables Γ) fun _ => Bool × B) fun _ w => (true, w)
  have shiftedTeich : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x => x.1.2 := IsDefinableFamily.pull (hD.var _) (Hom.adjoinProj (withNatAndVariables Γ) _)
  refine UniformlyDefinable.congr (definable_exists_ext hD (Γ := withNatAndVariables Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).rationalEval (D p.1) (fun w => v (true, w)) ∧
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, true, m))) = (C p.1 x.1).rationalEval p.2 x.2)
    (hD.and (definable_eq_fromCoeffs hD (hφ.pull (pairCoeffProj Γ)) hShiftChain5 v1)
        (definable_ratio_eq hD hT hP hCLe (definablePoly_gridPoly_slice hD hP hShiftChain5 v1 false) (definablePoly_gridPoly_slice hD hP hShiftChain5 v1 true)
          (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') shiftedTeich true) (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') shiftedTeich false)))) fun p x => ?_
  show (φ p.1 x.1)⁻¹ = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, -⟩ := exists_common_coeff_rep hR hP (hn p.1 x.1) (hDeg4 p.1 x.1) (hDeg4 p.1 x.1)
    refine ⟨v, e1, ?_⟩
    rw [← h, e1, PlaneCurveField.rationalEval, inv_div]
  · rintro ⟨v, e1, h⟩
    rw [e1, PlaneCurveField.rationalEval, inv_div, ← h]

end
end GradedExistence
end ArithmeticCore.Vojta
