/- Reading edition
Combines auxiliary point bounds, Witt vector criteria, coordinate transfer and homogeneous
relation construction to establish the reduction for auxiliary parameter estimates.
-/

module
public import P.Arithmetic.W.WittAuxiliaryNormDivisibility

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open ArithmeticCore.V (evaluationHom2)

def AuxiliaryPointBounds : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (k d a E : ℕ)
  (μ : Type) [Fintype μ] [DecidableEq μ] (mon : μ → σ →₀ ℕ) (r : ℝ), 0 < r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ), 0 < ρ → ρ ≤ 1 →
  BoundedRationalSpecialization den num k ρ J c z τ M →
  (∀ b : μ → 𝓞 F, (∀ i, logHouse (b i) ≤ r * J) → ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0) →
  ∃ (x : AuxiliaryRelationVar α β μ → 𝓞 F) (w : ℕ), (∀ l, x (.inl l) = z l) ∧
    (∀ q, eval x (clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0) ∧
    x (.inr (.inl 1)) = x (.inr (.inl 0)) * evaluationHom2 c (z ∘ .inl) den ∧
    x (.inr (.inl 2)) = z (.inl u) ^ a * x (.inr (.inl 1)) ^ E ∧ x (.inr (.inl 3)) = w ∧ 0 < w ∧
    x (.inr (.inl 0)) ≠ 0 ∧ (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det ≠ 0 ∧
    (∀ l, logHouse (x l) ≤ C * J) ∧ Real.log w ≤ (r + C) * J ∧
    (∀ b j, logHouse (x (.inr (.inr (.inr (b, j, true))))) ≤ Real.log w - r * J / 2 + C * onePlusLogAbsDiscriminant F) ∧
    d * logHouse (x (.inr (.inl 1))) ≤ integerLogHeight (Algebra.norm ℤ (x (.inr (.inl 1)))) + C * onePlusLogAbsDiscriminant F ∧
    logHouse (x (.inr (.inl 1)) * evaluationHom2 c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det) ≤ C * J ∧
    ∀ q, ((clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤ C ∧
      ∀ m, logHouse ((clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ C * ρ * J

def AuxiliaryPointBoundsFromInputs : Prop :=
  HouseBoundsStatement → smallIndependentCongruentRows → specializationSizeBounds → AuxiliaryMultiplierBound → SpecializationEvaluationNaturality → AuxiliaryPointBounds

def AuxiliaryEstimatesFromComponents : Prop := HouseBoundsStatement → coordinateTransferBound → AuxiliaryNormDivisibility → specializationSizeBounds →
  AuxiliaryPointBounds → HomogeneousRelationOfMonomialSum → DenominatorFrobeniusPowerNonzero → WittConstantCoeffOfNormCoprime → SpecializationEvaluationNaturality → AuxiliaryParameterEstimates

theorem auxiliary_parameter_reduction (form : HomogeneousRelationOfMonomialSum) (coeff : WittConstantCoeffOfNormCoprime) (hFormAux4 : AuxiliaryPolynomialNaturality)
    (hPlaceApprox2 : NormBalancingMultiplierReduction) (hReduction14 : SpecializationEvaluationNaturality) (denominatorFrobeniusPower : DenominatorFrobeniusPowerNonzero)
    (hNormDivisibility : NormDivisibilityFromWittCriterion) (point : AuxiliaryPointBoundsFromInputs) (parts : AuxiliaryEstimatesFromComponents) : auxiliaryParameterReduction :=
  fun narrow wide algebra short bound reduction =>
    parts narrow wide (hNormDivisibility algebra coeff hFormAux4 hReduction14) bound
      (point narrow short bound (hPlaceApprox2 narrow reduction) hReduction14) form denominatorFrobeniusPower coeff hReduction14

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
