/- Reading edition
Defines a template bound weighted by dimension, conductor and discriminant over
good-reduction sets, and instantiates it for ideal heights, Néron-model ideals and
Faltings heights.
-/

module
public import P.AbelianHeights.S.SmoothModelsAndFormConductors

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open AlgebraicGeometry NumberField IsDedekindDomain Module Neron2

def ConductorHeightBoundShape (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety2 K),
    ImportedTopFormModel K A.functionField2 A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.HasGoodReductionAt2 w) →
    ∀ m : ImportedTopFormModel K A.functionField2 A.dim, m.Regular2 → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def IdealHeightBound2 (C : ℕ → ℕ → ℕ → ℕ) : Prop := ConductorHeightBoundShape C fun K _ _ A m H =>
  Eventually2 K A.functionField2 fun L' K' _ _ _ _ _ =>
    DegreeBelow2 m (smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K')) H

def NeronIdealHeightBound (C : ℕ → ℕ → ℕ → ℕ) : Prop := ConductorHeightBoundShape C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AbelianVariety2 L') [Algebra A.functionField2 A'.functionField2],
    IsCompositum2 (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.functionField2 A'.functionField2) →
      ∀ 𝒩 : ImportedSmoothModel A' (𝓞 L'), 𝒩.IsNeron2 ∨ IsProper 𝒩.hom →
        DegreeBelow2 m (𝒩.multiplierSet (m.formIn2 L' A'.functionField2)) H

def FaltingsHeightBound2 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ConductorHeightBoundShape C fun K _ _ _ m H => m.relFaltingsHeight2 ≤ ((finrank ℚ K * H : ℝ) : EReal)

def AllVarietiesOccurInFamilies2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K),
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.HasGoodReductionAt2 w) ∧
    ∃ m : ImportedTopFormModel K A.functionField2 A.dim, m.Regular2 ∧ ∀ m' : ImportedTopFormModel K A.functionField2 A.dim,
      m'.Regular2 ↔ ∃ a : K, m'.formIn2 K A.functionField2 = algebraMap K A.functionField2 a • m.formIn2 K A.functionField2

end ArithmeticCore.AbelianHeights2.Dual
