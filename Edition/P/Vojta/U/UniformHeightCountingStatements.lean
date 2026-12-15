/- Reading edition
Defines uniform finiteness and cardinality bounds for elements of bounded height in number
fields of fixed degree and states a reduction using these bounds.
-/

module
public import P.Vojta.P.PrincipalOpenStatements
public import P.Vojta.H.HeightInequalityStatements
public import P.AdditionalResults.U.UniformBoundedConductorFiniteness

@[expose] public section

namespace ArithmeticCore.V.Bounded2

open StatementData NumberField Height Module

def UniformHeightCountBound : Prop :=
  ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {z : F | logHeight₁ z ≤ B}.Finite ∧ {z : F | logHeight₁ z ≤ B}.ncard ≤ k

def ReductionUsingUniformHeightCount : Prop :=
  FgSubalgebraInPrincipalOpen → PrincipalOpenMonotone → AlgHomExtOnCoords → SpecializationBoundMonotone →
      TranscendenceBasisAlgebraic → HeightComparisonOnOpen → CoordHeightLeHeight →
    UniformHeightCountBound → UniformModelPairHeightConjecture → UniformBoundedConductorFiniteness

end ArithmeticCore.V.Bounded2
