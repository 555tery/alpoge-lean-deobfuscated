/- Reading edition
Defines integrality away from an integer and formulates bounds for torsion coordinates,
auxiliary primes and Galois differences, together with implications connecting these
bounds.
-/

import P.Consequences.I.IntegralityDescentAndCosetHeights
import P.Consequences.U.UniformBoundsForArithmeticPointActions

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

def ProductCompatibility.HasFullPairWitness (S : ProductCompatibility) (g : ℕ) (θ : S.k) : Prop :=
  S.DataAndLawsOfSize g θ ∧ ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
    (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.PointOfSize g Z chartIndex4 ζ T₀ ∧ S.specialisations Z = Set.univ

def ProductCompatibility.IntegralAwayFrom (S : ProductCompatibility) (N : ℕ) (x : S.G.RationalPoint2 S.E) : Prop :=
  ∀ O : ValuationSubring S.E, (N : S.E)⁻¹ ∈ O → S.Integral O x

variable (G : ℕ → ℕ)

def TorsionPolynomialReductionBound : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.HasFullPairWitness g θ → ∀ O : ValuationSubring S.E, S.IntegralGroupLaw O →
    (∀ u : S.G.RationalPoint2 S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → isFrobeniusLift O q σ → ∃ Φ : Polynomial ℤ, coprimeToCyclotomic Φ ∧
      BoundedIntPolynomial (G g) Φ ∧ ∀ u : S.G.RationalPoint2 S.E, IsOfFinAddOrder u → S.reducesTo2 O (Polynomial.aeval (S.act2 σ) Φ u) 0

def TorsionCoordinateBound : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.HasFullPairWitness g θ → ∃ V : Finset S.E, BoundedExceptionalSet (G g) V ∧
    ∀ (m : ℕ) (u : S.G.RationalPoint2 S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.Has2 y → y b = 1 → ∀ l, y l ∈ V

def ValuationTestSetBound : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.HasFullPairWitness g θ → ∃ V : Finset S.E, BoundedExceptionalSet (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.IntegralGroupLaw O

def AuxiliaryPrimeValuationBound : Prop :=
  ∀ (g N : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    N ≠ 0 → N.primeFactors.card ≤ g → BoundedExceptionalSet g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ ¬ p ∣ N ∧
      g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ isFrobeniusLift O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, isFrobeniusLift O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def SubgroupInvariantPolynomialBound : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.HasFullPairWitness g θ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.RationalPoint2 L) o b T (H : AddSubgroup (S.G.RationalPoint2 S.E)), S.PointOfSize g δ o b T → S.specialisations δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.InChart2 o e → (0 : S.G.RationalPoint2 S.E).Has2 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      BoundedExceptionalSet (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.RationalPoint2 S.E) x, p.Has2 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.RationalPoint2 S.E,
        p'.Has2 (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).Has2 y → y o = 1 → eval y (f o) ≠ 0 → p'.Has2 fun l => eval y (f l)

def GaloisDifferencePolynomialBound : Prop :=
  ∀ (S : ProductCompatibility) (g N : ℕ) (θ : S.k), S.HasFullPairWitness g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.IntegralityDescendsAwayFrom N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 Ω) o ξ T (Ψ : S.SpecialisationSubgroupData g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), BoundedExceptionalSet (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ coprimeToCyclotomic Φ ∧ BoundedIntPolynomial (G g) Φ ∧
      ∀ (x : S.G.RationalPoint2 S.E) w (n : ℕ), x.Has2 w → ImportedGeneralCase (G g) ξ T w → n ≠ 0 → S.IntegralAwayFrom N x →
        (∀ τ ∈ F.fixingSubgroup, S.act2 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.act2 σ) Φ (S.act2 τ x - x) ∈ Ψ.H

def GaloisDifferenceMultipleBound : Prop :=
  ∀ (S : ProductCompatibility) (g N : ℕ) (θ : S.k), S.HasFullPairWitness g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.IntegralityDescendsAwayFrom N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 Ω) o ξ T (Ψ : S.SpecialisationSubgroupData g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), BoundedExceptionalSet (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.RationalPoint2 S.E) w (n : ℕ), x.Has2 w → ImportedGeneralCase (G g) ξ T w → n ≠ 0 → S.IntegralAwayFrom N x →
        (∀ τ ∈ F.fixingSubgroup, S.act2 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.act2 τ x - x) ∈ Ψ.H

def TorsionPolynomialReductionStep : Prop := rationalSubfieldDegreeBound → FiniteTorsion → ClosedSubgroupFiniteIndexModel → integralReductionSubgroups →
  ∀ G G', IteratedLift 1 G G' → BoundedPowerActionAnnihilator G → TorsionPolynomialReductionBound G'
def TorsionCoordinateStep : Prop := ∀ G G' G'', IteratedLift 1 G G' → IteratedLift 1 G' G'' → QuantitativeInputs G → BoundedGenericLift G G' → BoundedIntegerPointCombination G →
  SpecialisationSizeBound G → TorsionCoordinateBound G''
def ValuationTestSetStep : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → TorsionCoordinateBound G → ValuationTestSetBound G'
def AuxiliaryPrimeValuationStep : Prop := ∀ G G', IteratedLift 1 G G' → BoundedPrimeAndFrobeniusLift G → AuxiliaryPrimeValuationBound G'
def SubgroupInvariantPolynomialStep : Prop :=
  ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → BoundedSpecialisation2 G → BoundedDifferenceEquations G → BoundedSpecializationEquations G → SubgroupInvariantPolynomialBound G'
def GaloisDifferencePolynomialStep : Prop := integralReductionSubgroups → localGroupLawEstimate → primePowerOrderDescent → ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G →
  TorsionPolynomialReductionBound G → TorsionCoordinateBound G → ValuationTestSetBound G → AuxiliaryPrimeValuationBound G → SpecialisationSizeBound G → SubgroupInvariantPolynomialBound G → GaloisDifferencePolynomialBound G'
def GaloisDifferenceMultipleStep : Prop :=
  ∀ G G', IteratedLift 1 G G' → GaloisDifferencePolynomialBound G → FactorialPeriodModuloFrame G → GaloisDifferenceMultipleBound G'
def TowerFinalBoundStep : Prop := integralReductionSubgroups → ∀ G G' G'', IteratedLift 1 G G' → IteratedLift 1 G' G'' → QuantitativeInputs G →
  BoundedGenericLift G G' → BoundedUniversalPoint G → BoundedIntegerPointCombination G → BoundedUniformFrameExistence G → GaloisDifferenceMultipleBound G → BoundedDifferentialBasis G →
  BoundedIntegralApproximation G → ValuativeChartBound G → ValuationTestSetBound G → SpecialisedCoordinateHeightBound G → AdjoinDegreeAndDiscriminantBound G → CosetHeightBoundAwayFromPrimes G''

end ArithmeticResults.LogCotangent2
