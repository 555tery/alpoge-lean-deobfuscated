/- Reading edition
Restates the height bound propositions with a polynomial-in-degree bound (2[K:ℚ]) raised
to an Ackermann exponent in the dimension.
-/

import P.Heights.A.AbelianVarietyHeightBoundStatements
set_option autoImplicit false

namespace CanonicalHeights2.Poly
open Module ArithmeticCore.AbelianHeights2

def UniformEmbeddingBound (T : ∀ {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {m : ℕ}, ImportedEmbedding A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (m : ℕ) (c : ImportedEmbedding A m), T c ((2 * finrank ℚ K) ^ ack 32 A.dim)

def ImportedLangSilverman : Prop := UniformEmbeddingBound fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, IsContentGenerator {P} → ImportedBelow A (B * c.canon2 P)

def heightBound_of_small_generators : Prop := UniformEmbeddingBound fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, IsContentGenerator {P | c.canon2 P ≤ t} → ImportedBelow A (B * t)

def DegreeBalance : Prop := UniformEmbeddingBound fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canon2 P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (RationalPoints A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.canon2 P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def regulatorBounds : Prop := UniformEmbeddingBound fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → RationalPoints A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.reg2 P ∧ (A.dim ≠ 0 → IsContentGenerator (Set.range P) → ImportedBelow A ((B * r) ^ r * c.reg2 P))

end CanonicalHeights2.Poly
