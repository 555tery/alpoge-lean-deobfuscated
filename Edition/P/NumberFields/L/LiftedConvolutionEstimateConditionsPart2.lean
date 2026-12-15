/- Reading edition
Formulates growth function identities, dyadic and grid convolution inequalities, a finite
sum formula for the map vector, and a local bound at points of zero volume.
-/

import P.NumberFields.L.LocalLiftPairsAndConvolutionPart2
import P.NumberFields.J.JoinDefectAndIntervalRemovalStatementsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.BoxBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def GrowthFunctionLatticeLaws : Prop :=
  ∀ A : LocalExpansionData, (∀ S : A.M.Sub Unit, A.Generated S → LocalLiftPair.Good (canonicalLift S)) ∧
    ∀ a b : LocalLiftPair A, LocalLiftPair.Good a → LocalLiftPair.Good b → LocalLiftPair.Good (a ⊔ b) ∧ LocalLiftPair.Good (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (LocalLiftPair.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (LocalLiftPair.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (LocalLiftPair.index a ℓ).toReal + ∑' ℓ, w ℓ * (LocalLiftPair.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.localJoinDefect ℓ a.1 b.1

def DyadicLiftedConvolutionBound : Prop :=
  ∀ (A : LocalExpansionData) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, LatticeConvolution.BoundedFiltration r Y → LatticeConvolution.BoundedFiltration r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.Generated (Y j) ∧ A.Generated (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.Generated S → A.Generated S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (LocalLiftPair.index (liftedConvolution r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (LatticeConvolution.conv r Y Z i)

def MapVectorGridSumFormula : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → GridBounded y δ R → GridBounded z δ R →
    A.B.mapVector ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal

def WeightedGridConvolutionBound : Prop :=
  ∀ (A : LocalExpansionData) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.isFiniteBasic y → A.isFiniteBasic z → GridBounded y δ R → GridBounded z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.Generated S → A.Generated S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.mapVector ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ))

def ZeroVolumeConvolutionBound : Prop :=
  ∀ (A : LocalExpansionData) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.isFiniteBasic y → A.isFiniteBasic z → GridBounded y δ R → GridBounded z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.bracket2 ℓ).volume3 n = 0 →
      (A.bracket2 ℓ).b y n + (A.bracket2 ℓ).b z n - A.B.mapVector ℓ y z ≤ (A.bracket2 ℓ).b (y ⊞₂ z) n

end ArithmeticCore.NumberFields.BoxEstimates.BoxBounds
