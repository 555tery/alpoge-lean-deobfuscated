/- Reading edition
Defines degree bounds for top forms over all Néron models, a uniform statement with
discriminant and bad-prime logarithmic error, and its descent and direct variants.
-/

module
public import P.AbelianHeights.C.ConductorDiscriminantHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open NumberField IsDedekindDomain Module Neron2

def HeightBelow2 (K : Type) [Field K] [NumberField K] (A : AbelianVariety2 K) (m : ImportedTopFormModel K A.functionField2 A.dim)
    (H : ℝ) : Prop := DegreeBelow2 m (smoothMultipliers2 K (𝓞 K) (m.formIn2 K A.functionField2)) H ∧
  ∀ 𝒩 : ImportedSmoothModel A (𝓞 K), 𝒩.IsNeron2 → DegreeBelow2 m (𝒩.multiplierSet (m.formIn2 K A.functionField2)) H

def uniformLogBoundStatement (C : ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety2 K),
    ImportedTopFormModel K A.functionField2 A.dim → ℝ → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.HasGoodReductionAt2 w) →
    ∀ m : ImportedTopFormModel K A.functionField2 A.dim, m.Regular2 → P K A m (C A.dim (finrank ℚ K) *
      (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|))

def descentFromEventualBound (C : ℕ → ℕ → ℕ) : Prop := uniformLogBoundStatement C fun K _ _ A m E => ∀ H,
  (Eventually2 K A.functionField2 fun L' K' _ _ _ _ _ => DegreeBelow2 m (smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K')) H) →
    HeightBelow2 K A m (H + E)

def uniformNeronDegreeBound (C : ℕ → ℕ → ℕ) : Prop := uniformLogBoundStatement C HeightBelow2

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
