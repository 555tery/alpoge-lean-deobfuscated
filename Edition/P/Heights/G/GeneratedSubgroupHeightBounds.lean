/- Reading edition
Defines the statement that, for positive-dimensional abelian varieties over number fields,
regular top forms satisfy height bounds governed by canonical heights of generating points
and by the regulator of independent generators.
-/

import P.Heights.P.PolynomialHeightBoundStatements
import P.AbelianHeights.A.AbelianHeightBoundStatements
set_option autoImplicit false

namespace CanonicalHeights2.Poly
open ArithmeticCore.AbelianHeights2

def Over {K : Ground2} [NumberField K] (A : AbelianVariety2 K) (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ ω : ImportedTopFormModel K A.functionField2 A.dim, ω.Regular2 → UniformExplicitBoundsForm.HeightBelow2 K A ω H

def ImportedOverGround : Prop := UniformEmbeddingBound fun {_ _ A _} c B => A.dim ≠ 0 → (∀ P, IsContentGenerator {P} → Over A (B * c.canon2 P)) ∧
  (∀ t, IsContentGenerator {P | c.canon2 P ≤ t} → Over A (B * t)) ∧ ∀ (r : ℕ) (P : Fin r → RationalPoints A), LinearIndependent ℤ P →
    IsContentGenerator (Set.range P) → Over A ((B * r) ^ r * c.reg2 P)

end CanonicalHeights2.Poly
