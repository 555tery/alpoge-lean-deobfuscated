/- Reading edition
Defines the unique coefficients expressing an element as a sum of p-th powers times powers
of x below p. The Cartier-type operator takes the coefficient attached to the power
x^{p−1}.
-/

module
public import P.AdditionalResults.N.NormalizedDerivationsAndSeparation

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
open Classical in
def pBasisCoordinates (x h : F) : Fin p → F :=
  if hu : ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) then hu.exists.choose else 0

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
def cartierOperator (x h : F) : F := pBasisCoordinates p x h ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

end FunctionFields
