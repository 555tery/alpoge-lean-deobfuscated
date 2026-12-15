/- Reading edition
Defines the uniform lifted model criterion and the atom, support, finite index,
evaluation, and perturbation estimates used to obtain uniform rule realization.
-/

import P.AdditionalResults.S.SingleModuleImport
import P.Arithmetic.R.RuleHeightAndComputabilityConditions

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

def uniformLiftedModelRealization (F : ℕ → ℕ) : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling)
    (m : ℕ), T.WellFormed → (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → liftedModelPrimeRealization T s m (F m) J
def liftedModelToRuleRealization : Prop := ∀ F : ℕ → ℕ, uniformLiftedModelRealization F → ArithmeticCore.E.uniformRulePrimeRealization F

def liftedAtomCountBound : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ),
    satisfiesStageHypotheses T s m → ∀ (b : Bool) (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)),
  atomCount (up T s b x) ≤ 7 * m ^ 2 * atomCount x
def ruleJoinCountAndPieceBounds : Prop := ∀ (T : ArithmeticCore.RuleSystem), T.WellFormed → ∀ r ∈ T.rules,
  atomCount (r.K T.o) = 1 + (r.pl.map fun f => atomCount f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.everyAtom (fun a => a.withinBounds T.k ∧ a.Support2 T.small) ∧
    (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ) : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k

def fixedScaleAtomBounds : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ), satisfiesStageHypotheses T s m →
  (G.InfiniteDepthScaling.M T.dep s : LatticeExpression (FieldInequalityAt T)).everyAtom (fun a =>
      FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.GenericFiberDistBound T a) ∧
  (G.InfiniteDepthScaling.CoordPolynomial T.dep s : LatticeExpression (FieldInequalityAt T)).everyAtom (fun a =>
      FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.GenericFiberDistBound T a)
def falseLiftAtomBoundsAndSupport : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ),
    satisfiesStageHypotheses T s m → ∀ x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V),
  x.everyAtom (fun a => a.withinBounds T.k ∧ a.Support2 T.small) → (up T s false x).everyAtom (fun a =>
      FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T none a)
def trueThresholdAtomBoundsAndSupport : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ),
    satisfiesStageHypotheses T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (ArithmeticCore.Constraint.t z U θ : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k →
  (up T s true (.atom (.t z U θ))).everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧
      FieldInequalityAt.supportedAtVertex T (some z) a)
def liftedEvalLeM : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type} [Lattice 𝔏]
    (val : FieldInequalityAt T → 𝔏) (b : Bool)
  (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)), (up T s b x).eval val ≤ (G.InfiniteDepthScaling.M T.dep s :
      LatticeExpression (FieldInequalityAt T)).eval val
def evalMLeSingle : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type} [Lattice 𝔏]
    (val : FieldInequalityAt T → 𝔏) (β : G.SignedDigitExpansion T.dep),
  (G.InfiniteDepthScaling.M T.dep s : LatticeExpression (FieldInequalityAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩

def ruleJoinEvalLowerBounds : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type}
    [Lattice 𝔏] (val : FieldInequalityAt T → 𝔏) (r : ArithmeticCore.Rule2 T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val

def supportedPsiLowerBound : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ) (dp : T.V →
    T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : LatticeModel2 T s m dp w ε) (v : Option T.V) (x : LatticeExpression (FieldInequalityAt T)), x.everyAtom (fun a =>
      FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T v a) → atomCount x ≤ w →
  -((3 * (atomCount x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
def supportedIoUpperBound : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ) (dp : T.V →
    T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : LatticeModel2 T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : LatticeExpression (FieldInequalityAt T)),
  x.everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T v a) →
      x'.everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T v a) →
      atomCount x + atomCount x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
def psiLowerBoundToIoUpperBound : Prop := supportedPsiLowerBound → supportedIoUpperBound

def thresholdFiniteIndexBound : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ) (dp : T.V →
    T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : LatticeModel2 T s m dp w ε), satisfiesStageHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.finiteIndex r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
def deriveThresholdFiniteIndexBound : Prop := supportedIoUpperBound → fixedScaleAtomBounds →
    trueThresholdAtomBoundsAndSupport → falseLiftAtomBoundsAndSupport → liftedAtomCountBound →
    ruleJoinCountAndPieceBounds → wellFormedRuleBounds → thresholdFiniteIndexBound
def rulePieceFiniteIndexBound : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ) (dp : T.V →
    T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : LatticeModel2 T s m dp w ε), satisfiesStageHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.finiteIndex r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (ValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) +
      ValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
def deriveRulePieceFiniteIndexBound : Prop := supportedIoUpperBound → thresholdFiniteIndexBound →
    falseLiftAtomBoundsAndSupport → trueThresholdAtomBoundsAndSupport → liftedAtomCountBound →
    ruleJoinCountAndPieceBounds → wellFormedRuleBounds → ruleJoinEvalLowerBounds → rulePieceFiniteIndexBound
def weightedRuleInequality : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ) (dp : T.V →
    T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : LatticeModel2 T s m dp w ε), satisfiesStageHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * ValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (ValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) +
      ValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
def deriveWeightedRuleInequality : Prop := rulePieceFiniteIndexBound → supportedPsiLowerBound →
    falseLiftAtomBoundsAndSupport → trueThresholdAtomBoundsAndSupport → liftedAtomCountBound → liftedEvalLeM →
    evalMLeSingle → ruleJoinCountAndPieceBounds → wellFormedRuleBounds → ruleJoinEvalLowerBounds → weightedRuleInequality

def mappedLiftEvaluationIdentity : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (p :
    ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p)
  (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ) (E : G.IsPlaneNorm T.dep →
      PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) → ∀ (b : Bool) (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)),
  G.evalConstraintExpr s ζ E σ y' x =
    ((up T s b x).map (G.StageDatum.map fun v : CoordinateFamily T => fun l => ((y' v.1 l : ℤ) :
        ZMod (p ^ T.n)))).eval (G.stageSubspace ζ E σ)
def liftCongrZeroAtOrigin : Prop := ∀ (T : ArithmeticCore.RuleSystem) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
  (p : ℕ) (y' : T.V → T.ι → ℤ), T.WellFormed → ArithmeticCore.E.AdmissibleCoordinates T Q J q y e →
  (∀ v, ArithmeticCore.E.scaledCongruence q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0
def ruleExpressionListBounds : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ),
    satisfiesStageHypotheses T s m →
  (∀ x ∈ cmFieldPropertiesProof T s, x.everyAtom (FieldInequalityAt.withinBounds T m) ∧ atomCount x ≤ 35 * m ^ 3) ∧
      ((cmFieldPropertiesProof T s).map atomCount).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ cmFieldPropertiesProof T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ cmFieldPropertiesProof T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ cmFieldPropertiesProof T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ cmFieldPropertiesProof T s
def deriveRuleExpressionListBounds : Prop := liftedAtomCountBound → falseLiftAtomBoundsAndSupport →
    trueThresholdAtomBoundsAndSupport → ruleJoinCountAndPieceBounds → wellFormedRuleBounds → ruleExpressionListBounds

def relativeValuePerturbationBound : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [ValuedLattice L₁] [Lattice L₂]
    [ValuedLattice L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |ValuedLattice.val a - ValuedLattice.val a'| ≤ α → |ValuedLattice.val (a ⊓ b) - ValuedLattice.val (a' ⊓ b')| ≤ β →
  |ValuedLattice.rel a b - ValuedLattice.rel a' b'| ≤ α + β
def ruleRelativeApproximationBounds : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m :
    ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : LatticeModel2 T s m dp w ε), satisfiesStageHypotheses T s m → 0 ≤ ε → 35 * m ^ 3 ≤ w →
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (ζ :
      EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ)
    (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) →
  L.approximatesStageValues T (cmFieldPropertiesProof T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))) → ∀ r ∈ T.rules,
  |ValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
      ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε) ∧
  ∀ f ∈ r.pl, |ValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) -
      ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
    |ValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
      ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε)
def deriveRuleRelativeApproximation : Prop := mappedLiftEvaluationIdentity → ruleExpressionListBounds →
    relativeValuePerturbationBound → ruleRelativeApproximationBounds
def weightedRulePerturbationBound : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
def combinedRuleErrorBound : Prop := ∀ (k m : ℕ) (C γ boxAverage : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * boxAverage →
    0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / boxAverage +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)

end ArithmeticCore.E.LiftedConstraints
