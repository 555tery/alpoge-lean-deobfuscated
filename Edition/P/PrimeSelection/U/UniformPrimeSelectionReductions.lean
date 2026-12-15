/- Reading edition
Defines explicit growth functions and formulates reductions from Frobenius data through
rule lifting and admissible lengths to uniform prime selection and height bounds.
-/

import P.PolynomialCriteria.E.ExplicitPrimeSelectionRadicalCutoffs
import P.Arithmetic.I.IntegerVanishingAndConstraintSpaces
import P.Arithmetic.L.LiftedConstraintLatticeModels

namespace ArithmeticCore.PrimeBounds
def logRadius (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def auxiliaryHeight (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * logRadius (c * n) ^ 2) *
  (128 * n ^ 3 * logRadius (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def scaledGrowth (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * auxiliaryHeight c n E ^ 2)
def inputScale (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def amplifiedGrowth (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (inputScale s k) (AbcCriteria.amplificationFactor a s n k) + 1) * AbcCriteria.amplificationFactor a s n k
def enlargeGrowth (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := AbcCriteria.squareEnvelope (amplifiedGrowth (scaledGrowth L))
end ArithmeticCore.PrimeBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm E
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (CoordPolynomial truncatedSpace weightBelow translatedWeightAbove
    indicatorWeight2 integerWittPoint ev)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section CMFieldProperties2
variable {ι V : Type}
def joinedThresholdExpr (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : LatticeExpression (Constraint ι V) :=
  .joinExpressions (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
def contractAtom (e : ℝ) : Constraint ι V → Constraint ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
def atomThresholdAtLeast (x : ℝ) : Constraint ι V → Prop
  | .t _ _ θ => x ≤ θ
  | .c _ _ => True
def ruleThresholdAtom (grading_rep : V → ℝ) (r : Rule2 ι V) : LatticeExpression (Constraint ι V) := .atom (.t r.z r.T (grading_rep r.z))

structure AdmissibleLength [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : LatticeExpression (Constraint ι V) → LatticeExpression (Constraint ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ weightBelow p dep (PrimeFieldClosure p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p)
          (y v)) (indicatorWeight2 T) ((c - a - 2 * e) * N)) →
      ev (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (joinedThresholdExpr w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : LatticeExpression (Constraint ι V)) (F : CoordPolynomial
      (PrimeFieldClosure p) dep), T.Nonempty → 3 * e ≤ a →
    K.everyAtom (Constraint.withinBounds k) → atomCount K ≤ k → ev (PrimeFieldClosure p) dep (integerWittPoint p
        (PrimeFieldClosure p) (y z)) F ≠ 0 →
    (∀ G ∈ weightBelow p dep (PrimeFieldClosure p) 1 (3 * e * N), ∃ h : F * G ∈ truncatedSpace p dep (PrimeFieldClosure p) N,
      (⟨F * G, h⟩ : truncatedSpace p dep (PrimeFieldClosure p) N) ∈ ConstantTuple2.expressionSubmodule p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end CMFieldProperties2

def AuxiliaryEstimate (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : InfiniteDepthScaling, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (ζ : PrimePowerCombination W n) (σ : ℝ)
      (X : G.IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) → PrimeCoordinates.Uniform2 (fun ω α => X α ω) →
          ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      AdmissibleLength p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        ValuedLattice.rel (G.evalConstraintExpr s ζ X σ y (x.map (contractAtom (1 / E))))
            (G.evalConstraintExpr s ζ X σ y (x'.map (contractAtom (1 / E))))

section Weights2
variable (T : RuleSystem) (grading_rep : T.V → ℝ)
def satisfiesRuleBounds (len : LatticeExpression (Constraint T.ι T.V) → LatticeExpression (Constraint T.ι T.V) →
    ℝ) (dp : T.V → T.ι → ℝ) (u η : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ - u) * len (ruleThresholdAtom grading_rep r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len (ruleThresholdAtom grading_rep r) f.P + len (ruleThresholdAtom grading_rep r) (.atom (.t r.z {f.ϖ} r.θ)))).sum + η
def goodPrimeLift (s : InfiniteDepthScaling) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → integerLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleCoordinates T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W :
        PrimeCoordinates.ResidueClosureModel p) (ζ : PrimePowerCombination W T.n)
      (σ : ℝ) (X : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧
          CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) ∧
      PrimeCoordinates.Uniform2 (fun ω α => X α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, scaledCongruence q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        satisfiesRuleBounds T grading_rep (fun x x' => ValuedLattice.rel (G.evalConstraintExpr s ζ X σ y' x)
            (G.evalConstraintExpr s ζ X σ y' x'))
          (fun v l => integerLogHeight (y v l) / J) 0 (1 / m)
def goodPrimeLength (e : ℝ) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → integerLogHeight M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, AdmissibleCoordinates T Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, scaledCongruence q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) → ∃ len,
        AdmissibleLength p T.dep N e T.k y' len ∧ satisfiesRuleBounds T grading_rep len (fun v l =>
            integerLogHeight (y v l) / J) (2 * e) (1 / T.k)
def rulesWeightAdmissible (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, 2 * e ≤ grading_rep r.z ∧ grading_rep r.z ≤ T.k ∧ 2 * e ≤ r.θ ∧ (r.K T.o).everyAtom (atomThresholdAtLeast (2 * e))
end Weights2

def UniformRuleLiftBound (L : ℕ → ℕ → ℕ) : Prop := ∀ (T : RuleSystem) (grading_rep : T.V → ℝ) (s : InfiniteDepthScaling) (m : ℕ) (J : ℝ),
  LiftedConstraints.satisfiesStageHypotheses T s m → (∀ r ∈ T.rules, 0 ≤ grading_rep r.z ∧ grading_rep r.z ≤ T.k) →
      L T.n m ≤ J → goodPrimeLift T grading_rep s m (L T.n m) J
def lengthBoundHolds (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : RuleSystem) (grading_rep : T.V → ℝ) (c E : ℕ), T.WellFormed →
  (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → rulesWeightAdmissible T grading_rep (1 / E) →
  goodPrimeLength T grading_rep (1 / E) (F c T.n E T.k) (F c T.n E T.k)

def frobeniusToRuleLiftReduction : Prop := HasUniformCoordinateApproximation.FrobeniusDataAtScale →
    UniformRuleLiftBound HasUniformCoordinateApproximation.poweredCubicBound
def scaleToLengthReduction : Prop := AuxiliaryEstimate auxiliaryHeight → ∀ L, UniformRuleLiftBound L → lengthBoundHolds (scaledGrowth L)
def lengthToSelectionReduction : Prop :=
  PolynomialElimination.GridExtension PolynomialElimination.gridBound → ∀ F, lengthBoundHolds F →
      AbcCriteria.IsUniformBound coordinateVanishingCriterion (amplifiedGrowth F)
def HeightBound : Prop := AbcCriteria.SizeBound → ∀ (L : ℕ → ℕ → ℕ) (K j : ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2 ^ (AbcCriteria.depth j + 1) ^ 2 ≤ m → L (AbcCriteria.depth j + 1) m ≤ m ^ K) →
  AbcCriteria.cutoffAt (enlargeGrowth L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (AbcCriteria.depth j + 1) ^ 2 * K)

end ArithmeticCore.PrimeBounds
