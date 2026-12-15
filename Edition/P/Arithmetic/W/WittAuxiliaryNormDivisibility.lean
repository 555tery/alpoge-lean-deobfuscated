/- Reading edition
Defines a norm divisibility criterion for auxiliary polynomial evaluations and its
reduction to Witt determinant vanishing, coefficient nonvanishing and specialization
identities.
-/

module
public import P.Arithmetic.A.AuxiliaryArithmeticPrerequisites

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open ArithmeticCore.V (evaluationHom2)

def SpecializationEvaluationNaturality : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (evaluationHom2 c x g)

def DenominatorFrobeniusPowerNonzero : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n → (eval x den).coeff 0 ≠ 0 →
    denominatorFrobeniusPower p K n (β := β) den ≠ 0

def AuxiliaryNormDivisibility : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (γ α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (τ : AuxiliaryRelationVar α β μ → ℝ)
    (γ' t s : ℝ) (bounds9 : ℕ → ℝ) (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (x : AuxiliaryRelationVar α β μ → 𝓞 F)
    (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
    (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) →
    (∀ i, (specialize (ϕ i ∘ c) den).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, IsLiftData p (PrimeCoordinates.PrimeFieldClosure p) n (specialize (ϕ i ∘ c) den) (fun l => specialize (ϕ i ∘ c) (num l)) e u
      (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ bounds9 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤
      bounds9 (j + 1)) →
    (∀ Q ∈ null (ι := AuxiliaryRelationVar α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k'
        (fun q => eval₂ ((WittVector.map C).comp (ϕ q.2))
          (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2))
          (clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1))
        (fun q => τ q.1) bounds9
        (fun j _ => (∏ i, wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else G (j - 1))) (d + 1),
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun q => ϕ q.2 (x q.1)) Q = 0) →
    (p : ℤ) ∣ Algebra.norm ℤ (x (.inr (.inl 1)) * evaluationHom2 c (fun l => x (.inl (.inl l))) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det)

def NormDivisibilityFromWittCriterion : Prop :=
  wittDeterminantVanishingCriterion → WittConstantCoeffOfNormCoprime → AuxiliaryPolynomialNaturality → SpecializationEvaluationNaturality → AuxiliaryNormDivisibility

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
