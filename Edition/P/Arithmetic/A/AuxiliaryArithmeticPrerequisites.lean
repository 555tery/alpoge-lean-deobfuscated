/- Reading edition
Defines conditions for homogeneous relations, nonvanishing Witt coordinates, compatibility
of polynomial operations with ring maps and multipliers controlling logarithmic houses and
norms.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

def HomogeneousRelationOfMonomialSum : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ), Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ) (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, logHouse (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 → hasSmallHomogeneousRelation κ L y

def WittConstantCoeffOfNormCoprime : Prop := ∀ (F : Type) [Field F] [NumberField F] (d p : ℕ) [Fact p.Prime]
  (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (x : 𝓞 F),
  (∀ y, ∏ i, σ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) → ¬ (p : ℤ) ∣ Algebra.norm ℤ x →
    ∀ i, (σ i x).coeff 0 ≠ 0

def AuxiliaryPolynomialNaturality : Prop :=
  (∀ (α β σ μ R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (q : β ⊕ Bool ⊕ μ × μ),
    map f (clearedSubstitution den num e u a E mon q) = clearedSubstitution (map f den) (fun l => map f (num l)) e u a E mon q) ∧
  ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (g : MvPolynomial (γ ⊕ α) ℤ),
    specialize (f ∘ c) g = map f (specialize c g)

def AuxiliaryMultiplierBound : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (D : 𝓞 F) (T : ℝ), D ≠ 0 → logHouse D ≤ T → ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ logHouse ζ ≤ d * T + C * onePlusLogAbsDiscriminant F ∧
    logHouse (ζ * D) ≤ T + C * onePlusLogAbsDiscriminant F ∧ d * T ≤ integerLogHeight (Algebra.norm ℤ (ζ * D)) + C * onePlusLogAbsDiscriminant F

def NormBalancingMultiplierReduction : Prop := HouseBoundsStatement → IdealLogApproximation → AuxiliaryMultiplierBound

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
