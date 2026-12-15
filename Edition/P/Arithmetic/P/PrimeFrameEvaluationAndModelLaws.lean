/- Reading edition
Formulates bounds for prime frame evaluations, their approximation under reduction, and
the construction of lattice models satisfying lifted constraints.
-/

import P.Arithmetic.L.LayeredChainAndPrimeFrameEstimates
import P.Arithmetic.L.LiftedConstraintLatticeModels

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

def nearFixedUnderInverseRenaming : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : FrobeniusData d n) {dep : ι → ℕ}
  (F : IsPlaneNorm dep → IntegerObservable) (z : ι → ℤ) (g : finiteRenamingGroup) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → IsAdapted (renameFamily2 g F) (G.survives dep z F) p' →
  HasBoundedFibers.HasModApproxInvariantApprox S F y e (p + p') m → HasBoundedFibers.HasModApproxInvariantApprox S F (g⁻¹ • y) e p m
def ScaledShearNondegeneracyAndTranslation : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (SubmodulesInCoordinateSpan : ι → ℕ) (z : ι → ℤ)
  (E : IsPlaneNorm dep → SampleDomain → ZMod N), IsUnit (q : ZMod N) →
  (Uniform2 (fun ω α => E α ω) → Uniform2 fun ω α => linear_theta_comparison q SubmodulesInCoordinateSpan z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ SubmodulesInCoordinateSpan l * y l = z l) → G.survives dep y (linear_theta_comparison q SubmodulesInCoordinateSpan 0 E) = linear_theta_comparison q SubmodulesInCoordinateSpan z E
def reductionStabilizerLaws : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), (∀ z s t b, a.IsStabilizerInvariant (a.exponent_arith_bound z s t b)) ∧
  ∀ {α : Type} (U : α → LocalSubmoduleFamily A n (IsPlaneNorm dep)) (x : LatticeExpression α), (∀ i, a.IsStabilizerInvariant (U i)) → a.IsStabilizerInvariant fun P E => x.eval fun i => U i P E
def weightedDegreeLowerBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ (N : ℕ) (s t : SignedDigitExpansion dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.WittRepresentable a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.invLogPow 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight2 a.finiteBlockFiltration (G.wt dep s t) - 3 * K.invLogPow 9 * K.lam * K.J) ≤ d.D y
def existsStepWithValueLowerBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ (w : IsPlaneNorm dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.WittRepresentable a.F w x (K.invLogPow 60) 100 1 →
  norm2 x.center2 ≤ K.Q * K.lam → localFiltrationValue d a.q a.Λ x ≤ 2 * K.invLogPow 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.invLogPow 4 ∧ -(K.invLogPow 4 * K.J) ≤ constrainedValue d a.q a.Λ (x.step l)
def frameEvaluationExistence : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Std → RectangleRepresentation K dep τ → Nonempty a.WeightedFiltrationData

def scaledStepReductionEstimate : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : SignedDigitExpansion dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  hasNormalizedWeights s t → K.WittRepresentable (G.survives dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.invLogPow 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.HasLocalSubmoduleApproximation (y.step l) (a.exponent_arith_bound z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def reductionApproximationLatticeLaws : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : LocalSubmoduleFamily A n (IsPlaneNorm dep)) (ϱ secondWeight : ℝ) (c c' : ℕ), a.HasLocalSubmoduleApproximation T U ϱ c →
  (ϱ ≤ secondWeight → c ≤ c' → a.HasLocalSubmoduleApproximation T U secondWeight c') ∧ (a.HasLocalSubmoduleApproximation T' U' secondWeight c' → c + c' ≤ K.Q ^ 9 →
    a.HasLocalSubmoduleApproximation (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.HasLocalSubmoduleApproximation (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def LocalApproximationLatticeLaws : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → LocalSubmoduleFamily A n (IsPlaneNorm dep)) (ϱ : ℝ) (c : ℕ) (x : LatticeExpression α),
    x.everyAtom (fun i => a.HasLocalSubmoduleApproximation (f i) (U i) ϱ c) → atomCount x * (c + 1) ≤ K.Q ^ 9 →
    a.HasLocalSubmoduleApproximation (x.eval f) (fun P E => x.eval fun i => U i P E) (atomCount x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (atomCount x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : LocalSubmoduleFamily A n (IsPlaneNorm dep)) (ϱ secondWeight : ℝ) (c c' : ℕ), a.HasLocalSubmoduleApproximation T U ϱ c → a.HasLocalSubmoduleApproximation T' U secondWeight c' → c + c' ≤ K.Q ^ 9 →
    ValuedLattice.dist2 T T' ≤ 2 * (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60)
def frameEvaluationReductionEstimates : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, (∀ (g : finiteRenamingGroup) z s t (l : ℤ), hasNormalizedWeights s t → IsAdapted (renameFamily2 g a.F) (G.survives dep z a.F) K.π →
    a.HasLocalSubmoduleApproximation (actOnSub A g ((V.x s t).step l)) (a.exponent_arith_bound z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.HasLocalSubmoduleApproximation (actOnSub A g ((V.x s t).step l)) (a.exponent_arith_bound 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.withinBounds x → a.HasLocalSubmoduleApproximation (V.val x) (V.agreeOn x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.HasLocalSubmoduleApproximation (V.val x) (a.exponent_arith_bound x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def RenamingControl : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, ∀ x : LatticeExpression (G.StageDatum dep (ι → ℤ)), x.everyAtom a.withinBounds → atomCount x ≤ K.Q →
  A.Generated (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    HasBoundedFibers.HasModApproxInvariantApprox K.S a.F ((N : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def expressionValueGramUpperBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : LatticeExpression (G.StageDatum dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).volume3 p = 0 → HasWeightedPointBounds K a.q a.Λ a.F ω p → x.everyAtom a.withinBounds → atomCount x ≤ K.Q →
  constrainedValue d a.q p (x.eval V.val) ≤ K.J * pairing2 (Filtration2.indicator2 (x.eval V.val)).center2 (V.x 0 fun β => ω (G.SignedDigitExpansion.slot β)).center2 + K.invLogPow 3 * K.J
def RectangleThreshold : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, ∀ t : SignedDigitExpansion dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.invLogPow 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : LocalGeodesicModel K dep τ} (V : a.WeightedFiltrationData)
def hasExpressionValueUpperBound : Prop := ∀ z (x : LatticeExpression (G.StageDatum dep (ι → ℤ))), a.IsAdmissibleExtension z → x.everyAtom a.withinBounds → atomCount x ≤ K.Q → a.latticeValue z (x.eval V.val) ≤ K.invLogPow 2 * K.J
def hasStageValueLowerBound : Prop := ∀ z (x : G.StageDatum dep (ι → ℤ)), a.IsAdmissibleExtension z → a.withinBounds x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ HasBoundedPrimePowerFactorization K a.q a.SubmodulesInCoordinateSpan x.y) → -(K.invLogPow 2 * K.J) ≤ a.latticeValue z (V.val x)
def hasDepthOneCongruenceBound : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : SignedDigitExpansion dep → ℝ≥0), a.IsAdmissibleExtension z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.SignedDigitExpansion.slot β = l then 1 else 0) →
  Preliminaries.weightedShiftedRelation A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.invLogPow 2 * K.J
def hasLiouvilleBound : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : LatticeExpression (G.StageDatum dep (ι → ℤ))), a.IsAdmissibleExtension z → a.HasAlmostFixedWeightedPoint ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.everyAtom a.withinBounds → x'.everyAtom a.withinBounds → atomCount x + atomCount x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.SignedDigitExpansion.slot β), γ⟩ ≤ x'.eval V.val →
  joinDefectAwayFrom A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * ValuedLattice.rel (x.eval V.val) (x'.eval V.val) -
    a.latticeValue z (x.eval V.val) - a.latticeValue 0 (x'.eval V.val) + K.invLogPow 2 * K.J
def approximatesStageValues : Prop := ∀ (𝒲 : List (LatticeExpression (G.StageDatum dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.everyAtom a.withinBounds) → (𝒲.map atomCount).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : IsPlaneNorm dep → SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |ValuedLattice.val (x.eval V.val) -
      ValuedLattice.val (x.eval fun i => a.exponent_arith_bound i.y i.s i.t (i.β * K.sig) P E)| ≤ atomCount x * (6 / (K.Q : ℝ) ^ 4)
end

def BoundedExpressionReduction : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, hasExpressionValueUpperBound V
def stageValueLowerBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, hasStageValueLowerBound V
def UniformityBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Std → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, hasDepthOneCongruenceBound V
def Liouville : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, hasLiouvilleBound V
def FrobeniusPointReduction : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, approximatesStageValues V

def rescaledVector {ι V : Type} (q : ℕ) (SubmodulesInCoordinateSpan : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (SubmodulesInCoordinateSpan l - e v l)
def ExpressionAtomBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} (T : RuleSystem) (K : ValueContext d T.n) (s : CoordinateModels.InfiniteDepthScaling) (m : ℕ),
  LiftedConstraints.satisfiesStageHypotheses T s m → K.Q = 100 * m ^ 3 → RectangleRepresentation K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def EvaluationInput : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} (T : RuleSystem) {K : ValueContext d T.n} (a : LocalGeodesicModel K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.Admissible6 → K.Q ^ 12 ≤ Q' → AdmissibleCoordinates T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.SubmodulesInCoordinateSpan l) ∧ (∀ v, a.IsAdmissibleExtension (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v)) ∧ rescaledVector a.q a.SubmodulesInCoordinateSpan y e T.o = 0 ∧
    ∀ v ∈ T.small, HasBoundedPrimePowerFactorization K a.q a.SubmodulesInCoordinateSpan (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v)
def BoundedCoreSlope : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} (T : RuleSystem) {K : ValueContext d T.n} (a : LocalGeodesicModel K T.dep T.τ) (V : a.WeightedFiltrationData)
  (s : CoordinateModels.InfiniteDepthScaling) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.Admissible6 → LiftedConstraints.satisfiesStageHypotheses T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → AdmissibleCoordinates T Q' K.J a.q y e → (∀ r ∈ T.rules, a.HasAlmostFixedWeightedPoint r.ω) → hasExpressionValueUpperBound V → hasStageValueLowerBound V → hasDepthOneCongruenceBound V → hasLiouvilleBound V →
  ∃ L : LiftedConstraints.LatticeModel2 T s m (fun v l => integerLogHeight (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : LatticeExpression (LiftedConstraints.FieldInequalityAt T), ValuedLattice.val (x.eval L.val) =
      ValuedLattice.val ((x.map (G.StageDatum.map fun v : LiftedConstraints.CoordinateFamily T => rescaledVector a.q a.SubmodulesInCoordinateSpan y e v.1)).eval V.val)
def BoundedSlopeConclusion : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} (T : RuleSystem) (K : ValueContext d T.n) (s : CoordinateModels.InfiniteDepthScaling) (m Q' : ℕ), K.Std →
  LiftedConstraints.satisfiesStageHypotheses T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → LiftedConstraints.liftedModelPrimeRealization T s m Q' K.J

end ArithmeticCore.E.InfiniteDepthScaling
