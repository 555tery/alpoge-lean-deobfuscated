/- Reading edition
Formulates computable bounds for triangular chart covers and ideal membership certificates
in ordinary and Witt coordinates, including a proposed implication between the two
membership statements.
-/

module
public import P.AbelianHeights.Q.QuotientNormAndWittFormulas

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def JacobianPresentation.HasComplexityAtMost {ι : Type} [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ (∀ i, (V.eqn i).totalDegree ≤ s ∧ ∀ a, |(V.eqn i).coeff a| ≤ s) ∧
    V.Δ.totalDegree ≤ s ∧ ∀ a, |V.Δ.coeff a| ≤ s

def isBoundedPolynomialFamily {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ Fintype.card κ ≤ s ∧ ∀ j, (ρ j).totalDegree ≤ s ∧ ∀ a, |(ρ j).coeff a| ≤ s

def TriangularMembershipWithBounds (T C p₀ : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (s : ℕ), V.IsTriangular →
    V.HasComplexityAtMost s → ∀ (p : ℕ) [Fact p.Prime], p₀ s < p →
    ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C s) ∧
        map (Int.castRingHom K) V.Δ ^ T s * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def ComputableTriangularMembership : Prop :=
  ∃ T C p₀ : ℕ → ℕ, Computable T ∧ Computable C ∧ Computable p₀ ∧
    TriangularMembershipWithBounds T C p₀

def TriangularCoverWithBounds (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    isBoundedPolynomialFamily ρ s →
    ∃ (V : Fin (m s) → JacobianPresentation ι), (∀ t, (V t).IsTriangular ∧ (V t).HasComplexityAtMost (s' s)) ∧
      (∀ t j, (V t).Δ * ρ j ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval x ((V t).eqn i) = 0) ∧ aeval x (V t).Δ ≠ 0

def ComputableTriangularCover : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ TriangularCoverWithBounds m s'

def WittMembershipWithBounds (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (s k : ℕ), V.IsTriangular →
    V.HasComplexityAtMost s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2), A ∈ weightAtMost p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p ι S), V.IsPoint2 x →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weightAtMost p _ _ 1 (k₁ s k)) ∧
        V.frobeniusDelta p ^ T s k * A = ∑ i, ∑ j, B i j * (V.differenceChartEquations p i).coeff j

def ComputableWittMembership : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    WittMembershipWithBounds T k₁ p₀

def OrdinaryImpliesWittMembership : Prop := ComputableTriangularMembership → ComputableWittMembership

end ArithmeticCore.AbelianHeights2
