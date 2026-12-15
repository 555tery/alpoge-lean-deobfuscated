/- Reading edition
Defines separating reduction data and computable bounds for expressing vanishing
polynomials as combinations of ordinary or Witt chart equations after clearing
denominators.
-/

module
public import P.AbelianHeights.E.EffectiveTriangularChartMembership

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace JacobianPresentation

variable {ι : Type} [DecidableEq ι] (V : JacobianPresentation ι)

structure SeparatingReductionData where
  expTower : ι
  memSupport : expTower ∈ V.dependent
  degree : ℕ
  degree_pos : 0 < degree
  leading : MvPolynomial ι ℤ
  remainder : MvPolynomial ι ℤ
  hEquationEq : V.eqn ⟨expTower, memSupport⟩ = leading * X expTower ^ degree + remainder
  hRemainderDegree : remainder.degreeOf expTower < degree
  hEquationVars : ∀ v ∈ (V.eqn ⟨expTower, memSupport⟩).vars, v ∉ V.dependent ∨ v = expTower
  hLeadingVars : ∀ v ∈ leading.vars, v ∉ V.dependent
  denominator : MvPolynomial ι ℤ
  hDenominatorVars : ∀ v ∈ denominator.vars, v ∉ V.dependent
  numerator8 : ι → MvPolynomial ι ℤ
  numeratorVars : ∀ x ∈ V.dependent, x ≠ expTower → ∀ v ∈ (numerator8 x).vars,
    v ∉ V.dependent ∨ v = expTower
  dependentEqn : ∀ x : V.dependent, (x : ι) ≠ expTower →
    V.eqn x = denominator * X (x : ι) - numerator8 x
  discriminant : MvPolynomial ι ℤ
  hDiscriminantVars : ∀ v ∈ discriminant.vars, v ∉ V.dependent
  offset21 : MvPolynomial ι ℤ
  denominator5 : MvPolynomial ι ℤ
  derivationLaw : offset21 * V.eqn ⟨expTower, memSupport⟩ +
    denominator5 * pderiv expTower (V.eqn ⟨expTower, memSupport⟩) = discriminant
  hLeadingDvdDelta : leading ∣ V.Δ
  hDenominatorDvdDelta : denominator ∣ V.Δ
  hDiscriminantDvdDelta : discriminant ∣ V.Δ

def HasRealization : Prop := Nonempty V.SeparatingReductionData

end JacobianPresentation

def ordinaryDeltaExponentBound (s : ℕ) : ℕ := (s + 2) ^ 2

def ordinaryMultiplierDegreeBound (s : ℕ) : ℕ := 8 * (s + 2) ^ 3

def ordinaryVanishingBounds (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (s : ℕ), V.HasRealization →
    V.HasComplexityAtMost s → ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def hasComputableOrdinaryBounds : Prop :=
  ∃ T C : ℕ → ℕ, Computable T ∧ Computable C ∧ ordinaryVanishingBounds T C

def reductionDegreeBound (s : ℕ) : ℕ := 2 * (s + 1) ^ 4

def reducedPolynomialDegreeBound (s k : ℕ) : ℕ := k * (reductionDegreeBound s + s + 1)

def reductionMultiplierDegreeBound (s k : ℕ) : ℕ :=
  k + (reductionDegreeBound s + s + 1 + reducedPolynomialDegreeBound s k + k) * k + k * s

def wittDeltaExponentBound (T : ℕ → ℕ) (s k : ℕ) : ℕ := k + T s * (reducedPolynomialDegreeBound s k + 1)

def wittMultiplierWeightBound (T C : ℕ → ℕ) (s k : ℕ) : ℕ :=
  k + reductionMultiplierDegreeBound s k + s + (reducedPolynomialDegreeBound s k + 1) * (s * T s + C s)

def wittVanishingBounds (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (s k : ℕ), V.HasRealization →
    V.HasComplexityAtMost s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2), A ∈ weightAtMost p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p ι S), V.IsPoint2 x →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weightAtMost p _ _ 1 (k₁ s k)) ∧
        V.frobeniusDelta p ^ T s k * A = ∑ i, ∑ j, B i j * (V.differenceChartEquations p i).coeff j

def hasComputableWittBounds : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    wittVanishingBounds T k₁ p₀

end ArithmeticCore.AbelianHeights2
