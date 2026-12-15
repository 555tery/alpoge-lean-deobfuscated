/- Reading edition
Defines the primitive element, polynomial coefficient, common denominator and coordinate
height estimates needed to construct bounded integral representations of number field
elements.
-/

module
public import P.Arithmetic.I.IntegralGeneratorsAndWittEmbeddings

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory MvPolynomial NumberField

def smallIntegralPrimitiveElement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧ Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscriminantScale F

def primitivePolynomialHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F), Module.finrank ℚ F = d →
    (minpoly ℚ (θ : F)).natDegree = d → Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscriminantScale F →
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧ ∀ i, integerLogHeight (f.coeff i) ≤
          importedPrimitiveElementConstant d * logDiscriminantScale F

def boundedBezoutDenominator : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscriminantScale F →
    ∃ Δ : ℤ, Δ ≠ 0 ∧ (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      integerLogHeight Δ ≤ 4 * (d + 1) ^ 3 * logDiscriminantScale F ∧ ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x =
          ∑ a : Fin d, v a • θ ^ (a : ℕ)

def powerBasisCoordinateHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * logDiscriminantScale F →
    Δ ≠ 0 → integerLogHeight Δ ≤ 4 * (d + 1) ^ 3 * logDiscriminantScale F →
    ∀ (x : 𝓞 F) (v : Fin d → ℤ), (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) →
      ∀ a, integerLogHeight (v a) ≤ Real.log (max 1 (house (x : F))) + importedPrimitiveElementConstant d * logDiscriminantScale F

def primitiveElementAssembly : Prop := smallIntegralPrimitiveElement → primitivePolynomialHeightBound →
    boundedBezoutDenominator → powerBasisCoordinateHeightBound → ExistsIntegralGenerator

end ArithmeticCore
