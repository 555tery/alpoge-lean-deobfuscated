/- Reading edition
States implications chaining the rational auxiliary-polynomial criterion to the algebraic
version, then to the valuation-model criterion, and from that to the uniform number field
statement.
-/

module
public import P.Arithmetic.W.WittCertificateAuxiliaryPolynomialCriteria
public import P.Arithmetic.F.FilteredChartAuxiliaryPolynomials
public import P.Arithmetic.L.LatticeApproximationAndBasisStatements
public import P.Arithmetic.Q.QuantitativeWittRelationInputs

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Core


def rationalImpliesAlgebraicCriterion : Prop := ValuationLowerBound2 → algebraicPointCriterion

def algebraicImpliesModelCriterion : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
      ArithmeticCore.UniformSelection.AuxVar.AuxiliaryPolynomials p K) → algebraicPointCriterion → valuationModelCriterion

def TangentMinorDerivedBounds : Prop := valuationModelCriterion → StatementData.UniformNumberFieldAbc

end ArithmeticCore.UniformSelection.Core
