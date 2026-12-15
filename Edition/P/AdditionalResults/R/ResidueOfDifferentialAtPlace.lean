/- Reading edition
Defines the residue at a place by iteratively subtracting constant terms and dividing by
the uniformizer. Applies it to the coefficient of a differential written against the
derivation dual to x.
-/

module
public import P.AdditionalResults.D.DifferentialDivisorAndSpaces

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

def laurentDigitSeq (P : Place2 k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (laurentDigitSeq P g n - algebraMap k F (P.ev (laurentDigitSeq P g n))) / P.u

def localResidue (P : Place2 k F) (g : F) : k :=
  let N : ℕ := (-P.ord2 g).toNat + 1
  P.ev (laurentDigitSeq P (g * P.u ^ N) (N - 1))

variable (k) in
def residueMap8 (x : F) (P : Place2 k F) (h : F) : k := localResidue P (h * derivativeWrt k P.u x)

end FunctionFields
