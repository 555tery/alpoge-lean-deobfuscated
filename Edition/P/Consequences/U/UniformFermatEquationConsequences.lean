/- Reading edition
Defines uniform height gaps and Fermat-type finiteness statements for x^n+y^n=1 and
weighted variants over bounded-degree number fields, together with implications from
Northcott, uniform abc, and radical bounds.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants
public import P.Arithmetic.U.UniformPreperiodicPointBounds

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField IsDedekindDomain Module

def BoundedDegreeHeightGap : Prop :=
  ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → c ≤ ht x

def NorthcottImpliesUniformHeightGap : Prop := ArithmeticCore.PreperiodicPoints.BoundedHeightFiniteness2 → BoundedDegreeHeightGap

def UniformFermatFiniteness : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def UniformAbcImpliesFermat : Prop := UniformAbcAt 1 → UniformFermatFiniteness

def WeightedFermatHeightBound : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def UniformAbcImpliesWeightedFermat : Prop := UniformAbcAt 1 → WeightedFermatHeightBound

def RadicalHeightSupportBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Finset F) (x : F), (∀ z ∈ s, z ≠ 0) → x ≠ 0 →
    x ≠ 1 → (∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) →
      ∃ z ∈ s, v.valuation F z ≠ 1) →
    logarithmicRadical2 x ≤ 2 * ∑ z ∈ s, ht z

def GeneratedWeightedFermatBound : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def AbcImpliesGeneratedWeightedFermat : Prop :=
  RadicalHeightSupportBound → ArithmeticCore.PreperiodicPoints.DiscriminantBoundOfGeneratorHeights →
      BoundedDegreeHeightGap → UniformAbcAt 1 → GeneratedWeightedFermatBound

def HeightInvariantUnderExtension : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] (z : K),
    ht (algebraMap K F z) = ht z

def GeneratedToGeneralWeightedFermat : Prop := HeightInvariantUnderExtension → GeneratedWeightedFermatBound → WeightedFermatHeightBound

def GeneratedWeightedImpliesFermat : Prop := GeneratedWeightedFermatBound → UniformFermatFiniteness

end ArithmeticResults
