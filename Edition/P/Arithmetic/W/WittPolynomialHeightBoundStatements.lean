/- Reading edition
Formulates two arithmetic height bounds conditional on weighted Witt polynomial
identities, one for negative local logarithmic sums and another for norms of algebraic
integers.
-/

module
public import P.Arithmetic.H.HeightConductorEliminationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

def VanishesOnIdeal3 {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S) : Prop := ∀ g ∈ I, aeval x g = 0

def negativeLocalLogSum {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

def frobeniusScaledWittEval {ι ζ φ : Type} (p : ℕ) [Fact p.Prime] (z : φ → ζ → ι) (β : φ → ι)
    (R : φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ =>
        2) (x : CoordinateFamily p ι (PrimeCoordinates.PrimeFieldClosure p)) (f : φ) :
        PrimeCoordinates.PrimeFieldClosure p :=
  (x (β f)).coeff 0 ^ p * ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun i => x (z f i)) (R f)

def WittGluingCondition {ι ζ φ : Type} (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : CoordinateFamily p ι (PrimeCoordinates.PrimeFieldClosure p),
      VanishesOnIdeal3 I x₀ → (∀ f, (x₀ (β f)).coeff 0 ≠ 0) →
    ∃ R : φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => 2, (∀ f, R f ∈ weightAtMost p _ _ 1 k) ∧
        (∀ f, frobeniusScaledWittEval p z β R x₀ f ≠ 0) ∧
      ∀ x : CoordinateFamily p ι (PrimeCoordinates.PrimeFieldClosure p), VanishesOnIdeal3 I x → (∀ f,
          (x (β f)).coeff 0 ≠ 0) → ∀ f f', frobeniusScaledWittEval p z β R x f = frobeniusScaledWittEval p z β R x f'

def LocalLogSumBound : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (k : ℕ), WittGluingCondition I z β k → ∀ (d : ℕ), ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ ρ > (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), onePlusLogAbsDiscriminant F ≤ ρ * J →
          VanishesOnIdeal3 I t →
        (∀ l, ht (t l) ≤ C * J) → (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (ρ * J)) →
        negativeLocalLogSum (fun f => t (β f)) a b < δ * J

def AuxiliaryCoordinatesInGeneratedField {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) : Prop :=
  ∀ (K : Type) [Field K] (x : ι ⊕ ι' → K), VanishesOnIdeal3 I x →
    ∀ l, x (.inr l) ∈ Subfield.closure (Set.range fun i => x (.inl i))

def WeightedWittFactorCondition {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k : ℕ) (τ : ι → ℝ) (γ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : CoordinateFamily p (ι ⊕ ι') (PrimeCoordinates.PrimeFieldClosure p), VanishesOnIdeal3 I x₀ →
    ∃ P R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => 2, P ∈ weightAtMost p _ _ τ γ ∧
        P ∈ weightAtMost p _ _ 1 k ∧ R ∈ weightAtMost p _ _ 1 k ∧
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x₀ (.inl l)) P ≠ 0 ∧
      ∀ x : CoordinateFamily p (ι ⊕ ι') (PrimeCoordinates.PrimeFieldClosure p), VanishesOnIdeal3 I x →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) P =
          (x (.inl u)).coeff 0 ^ p * ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) R

def IntegerNormHeightBound : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k d : ℕ), 0 < k →
    AuxiliaryCoordinatesInGeneratedField I → ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ), onePlusLogAbsDiscriminant F ≤ ρ * J →
        VanishesOnIdeal3 I (Sum.elim (fun l => (x l : F)) t) → (∀ l, logHouse (x l) ≤ τ l * J ∧ τ l ≤ k) → 0 ≤ γ →
        WeightedWittFactorCondition I u k τ γ → integerLogHeight (Algebra.norm ℤ (x u)) < (d * γ + 1 / k) * J

end ArithmeticCore.FrobeniusProjectiveFiltration
