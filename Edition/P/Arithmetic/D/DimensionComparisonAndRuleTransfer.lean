/- Reading edition
Defines finite and limiting dimension comparisons, model existence and lattice realization
hypotheses, and their proposed implication for finding suitable primes in sequences of
rule system data.
-/

import P.Arithmetic.I.InfiniteDepthLatticeModel
import P.CoordinateModels.A.AdaptedGaussianFinitePlaces

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open AuxiliaryTheory.CoordinateModels (LatticeExpression ExponentVector InfiniteDepthScaling)

def StageDimensionComparison (X : ExponentVector) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (LatticeExpression (Constraint ι V) × LatticeExpression (Constraint ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.everyAtom (Constraint.withinBounds k) ∧
        q.2.everyAtom (Constraint.withinBounds k)) → 0 < η →
    ∃ (s : InfiniteDepthScaling) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p)
      (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n) (σ : ℝ) (E : IsPlaneNorm dep →
          PrimeCoordinates.SampleDomain → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → PrimeCoordinates.Uniform2 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ stageRelativeDimension s ζ E σ ∧ ∀ q ∈ 𝒲,
        |ValuedLattice.rel (evalConstraintExpr s ζ E σ y q.1) (evalConstraintExpr s ζ E σ y q.2) -
            stageRelativeDimension s ζ E σ * relativeDimensionGain p dep (s.N * σ) y q.1 q.2|
          ≤ η * stageRelativeDimension s ζ E σ

def InfiniteDepthModelExistence (X : ExponentVector) : Prop :=
  ∀ (R : GrowthScale) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (InfiniteDepthModel dep X R τ)
def ModelExistenceOfAdapted (X : ExponentVector) : Prop := (∀ R : GrowthScale, 0 < R.n →
    Nonempty (CoordinateModels.IsAdapted2 X R)) → InfiniteDepthModelExistence X

def LimitDimensionComparison (X : ExponentVector) : Prop :=
  ∀ (R : GrowthScale) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : InfiniteDepthModel dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → IntegerSequence) (𝒲 : List (LatticeExpression (Constraint ι V) × LatticeExpression (Constraint ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, Admissible3 R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.everyAtom (Constraint.withinBounds k) ∧ q.2.everyAtom (Constraint.withinBounds k)) → 0 < η →
    ∃ s : InfiniteDepthScaling, ∀ᶠ p in R.indexedPrimeFilter, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |ValuedLattice.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * relativeDimensionGain (p.2 : ℕ) dep (s.N *
          W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
def LimitComparisonOfStageComparison (X : ExponentVector) : Prop := StageDimensionComparison X → LimitDimensionComparison X

def naturalCoordinateSequence {ι V : Type} (Y : V → ι → IntegerSequence) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat

def RuleEvaluationBound (X : ExponentVector) : Prop :=
  ∀ (R : GrowthScale) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι →
      ℝ≥0) (W : InfiniteDepthModel dep X R τ) (s : InfiniteDepthScaling)
    (k : ℕ) {V : Type} (Y : V → ι → IntegerSequence) (o : V) (small : Set V) (r : Rule2 ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, Admissible3 R τ (Y v)) → Y o = 0 → (∀ v ∈ small, HasZeroLogGrowth R (Y v)) →
    r.S.everyAtom (Constraint.withinBounds k) → (r.K o).everyAtom (fun a => a.withinBounds k ∧ a.Support2 small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (Place2.fin (naturalCoordinateSequence Y r.z f.ϖ)).withinBounds R ∧
      0 < (Place2.fin (naturalCoordinateSequence Y r.z f.ϖ)).depth R ∧
          2 * (Place2.fin (naturalCoordinateSequence Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (Place2.fin (naturalCoordinateSequence Y r.z f.ϖ)).IsCoprime2 R (.fin
        (naturalCoordinateSequence Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (Place2.fin (naturalCoordinateSequence Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (Place2.fin (naturalCoordinateSequence Y r.z f.ϖ)).depth R * f.g *
        (ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum

def HasSuitablePrime (T : RuleSystem) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.rulesInequality p N y fun v l => integerLogHeight (y v l) / J
def SequenceHasSuitablePrime (T : RuleSystem) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ integerLogHeight (M i) ≤ T.k * J i) →
        ∃ i, HasSuitablePrime T (J i) (y i) (M i)

def RuleTransferOfLatticeEstimates (X : ExponentVector) : Prop := InfiniteDepthModelExistence X →
    LimitDimensionComparison X → RuleEvaluationBound X → ∀ T : RuleSystem, T.WellFormed → SequenceHasSuitablePrime T

end ArithmeticCore.G
