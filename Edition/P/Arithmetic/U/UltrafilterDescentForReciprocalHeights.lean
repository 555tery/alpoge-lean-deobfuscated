/- Reading edition
Formulates the ultrafilter ideal and exceptional tuple conditions needed to combine a
generic height inequality, a hyperbolic height bound and Northcott finiteness.
-/

module
public import P.Arithmetic.R.ReciprocalHeightBoundStatements
public import P.Arithmetic.R.ReciprocalDifferenceDivisor
public import P.Vojta.H.HeightInequalityStatements
public import P.Arithmetic.H.HeightAndFinitenessInputs

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def ultrafilterVanishingIdeal : Prop :=
  ∀ (m : ℕ) (L : ℕ → Type) [∀ j, Field (L j)] [∀ j, CharZero (L j)] (ρ : ∀ j, Fin m → L j) (U : Ultrafilter ℕ),
    ∃ P₀ : Ideal (MvPolynomial (Fin m) ℚ), P₀.IsPrime ∧ (∀ G, G ∈ P₀ ↔ ∀ᶠ j in U, aeval (ρ j) G = 0) ∧
      ∀ᶠ j in U, ∀ G ∈ P₀, aeval (ρ j) G = 0

def GenericPolynomialGridAvoidance : Prop :=
  ∀ (k n : ℕ) (P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ)) (q : MvPolynomial (Fin (k + n + 1)) ℚ), P₀.IsPrime →
    q ∉ Ideal.map (rename (rootIndex (n := n))) P₀ →
    ∃ (G₀ : MvPolynomial (Fin (k + 1)) ℚ) (D : ℕ), G₀ ∉ P₀ ∧
      ∀ (L : Type) [Field L] [CharZero L] (ρ : Fin (k + 1) → L), (∀ G ∈ P₀, aeval ρ G = 0) → aeval ρ G₀ ≠ 0 →
        ∀ Z : Finset L, D < Z.card → ∃ x : Fin n → L, (∀ i, x i ∈ Z) ∧ aeval (appendRootsAndPoints ρ x) q ≠ 0

def ReciprocalDifferenceHeightBound2 : Prop :=
  ∀ (N k e : ℕ) (κ : ℝ), Hyperbolic2 N (k + 2) → ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, IsNormalizedRootConfiguration ρ →
      ∀ (x₀ : L) (x : Fin (n + 1) → L), rootDifferenceProduct4 ρ x₀ ≠ 0 →
        (∀ i, rootDifferenceProduct4 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * rootDifferenceProduct4 ρ x₀ = rootDifferenceProduct4 ρ (x i)) ∧
          logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
          log |(discr L : ℝ)| ≤ κ * (logHeight₁ (x i) + rootHeightSum2 ρ + e)) →
        ∑ i, reciprocalDifferenceHeight ρ (x i) ≤ placeLogNormSum (badRootPlaces ρ ∪ ⋃ i, pointDifferencePlaces ρ (x i)) +
          ε * logHeight (appendRootsAndPoints ρ x) + log |(discr L : ℝ)| + e * C →
        logHeight₁ (x 0) ≤ C'

def HeightBoundFromPrimeEstimates : Prop :=
  ReciprocalHeightComparison → NewPrimeLogBound → ExceptionalPrimeLogBound → ArithmeticCore.V.Bounded2.NormalizedPointStatement →
    ArithmeticCore.ProjectiveVanishingOrders.FiniteVanishingOrderSupport → ReciprocalDifferenceHeightBound2

def hyperbolicBoundFromGenericHeight : Prop :=
  genericReciprocalHeightBound → ultrafilterVanishingIdeal → GenericPolynomialGridAvoidance →
      ReciprocalDifferenceHeightBound2 → ArithmeticCore.UniformDegreeBound2.BoundedHeightFiniteness2 →
    ∀ (N k e : ℕ) (κ : ℝ), Hyperbolic2 N (k + 2) → UniformPowerClassCardBound N k e κ

end ArithmeticCore.ReciprocalDifferenceHeights
