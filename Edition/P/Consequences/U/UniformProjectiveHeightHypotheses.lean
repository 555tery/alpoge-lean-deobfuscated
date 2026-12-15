/- Reading edition
Defines bounded polynomial data and uniform projective height estimates involving
numerator support and field discriminants, together with sufficient effective arithmetic
hypotheses.
-/

module
public import P.Consequences.C.CotangentGenerationHeightBounds
public import P.Vojta.A.ArithmeticHeightConjectureForms
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

def specialise2 {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

def DataOfSize2 (g : ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {r : ℕ} {ι : Type} [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : CotangentGenerators ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ ArithmeticCore.V.Vojta.Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧
  (∀ i, ∃ q, ArithmeticCore.V.Vojta.Bounded2 g q ∧ specialise2 θ q = ρ i) ∧
  ∀ a b l, ∃ q, ArithmeticCore.V.Vojta.Bounded2 g q ∧ specialise2 θ q = ω.c a b l

def UniformNumeratorSupportHeightBound (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : CotangentGenerators ρ, DataOfSize2 g θ ρ ω →
    ∀ (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ), ArithmeticCore.V.Vojta.Bounded2 g q → 0 < e →
    e ≤ g → (specialise2 θ q).IsHomogeneous e →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → aeval z (specialise2 θ q) ≠ 0 →
      logHeight z ≤ A g * logCoordinateRadical z (aeval z (specialise2 θ q)) e +
        B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def UniformHeightConductorBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : CotangentGenerators ρ, ω.Closed2 → DataOfSize2 g θ ρ ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 →
      (∀ i, aeval z (ρ i) = 0) → ¬ ω.HasFullRankDifferentialModel (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def EffectiveEstimatesToSupportBound : Prop :=
  ∀ G G' : ℕ → ℕ, ArithmeticCore.V.Vojta.IteratedLift 4 G G' →
      ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Size2.BoxEstimates →
    ArithmeticCore.V.Vojta.Field.charZeroPolynomialStatement → ArithmeticCore.V.Vojta.Field.JacobianStatement →
        ArithmeticCore.V.Vojta.Field.CharZeroFieldReduction →
    ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Field.finiteFamilyBounds →
    ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Field.LabelHeightStatement →
    ArithmeticCore.V.Vojta.TangentMinorHeightBound G (ArithmeticCore.V.Vojta.growthValue G) →
    UniformNumeratorSupportHeightBound G' (ArithmeticCore.V.Vojta.growthValue G')

def EffectiveEstimatesToHeightBound : Prop :=
  ∀ G G' : ℕ → ℕ, ArithmeticCore.V.Vojta.IteratedLift 4 G G' →
      ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Size2.BoxEstimates →
    ArithmeticCore.V.Vojta.Field.JacobianStatement → ArithmeticCore.V.Vojta.TangentMinorHeightBound G
        (ArithmeticCore.V.Vojta.growthValue G) →
    UniformHeightConductorBound (ArithmeticCore.V.Vojta.growthValue G')

end ArithmeticResults.GeneratedCotangent2
