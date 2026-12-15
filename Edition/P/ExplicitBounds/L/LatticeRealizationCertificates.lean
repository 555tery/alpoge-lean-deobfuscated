/- Reading edition
Defines tagged stage atoms, scaled lattice expressions, cost-bearing lattice realizations
approximating finite-field evaluations, a certificate list of expressions, and the size
and admissibility statements assembled about them.
-/

import P.Arithmetic.S.ScaledCongruenceVanishingCriteria

noncomputable section

namespace ArithBounds.LatticeRealization
open AuxiliaryTheory ArithmeticCore
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

variable (T : ArithmeticCore.RuleSystem)

def TaggedVertex : Type := T.V × Bool

instance : Zero (TaggedVertex T) := ⟨(T.o, false)⟩

abbrev StageAtom : Type := G.StageDatum T.dep (TaggedVertex T)

def StageAtom.IsBounded2 (m : ℕ) (a : StageAtom T) : Prop :=
  (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
    |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)

def StageAtom.GenericFiberDistBound (a : StageAtom T) : Prop := a.y = 0 ∧ a.s ≤ a.t

def StageAtom.matchesSlot : Option T.V → StageAtom T → Prop
  | some z, a => a.y = (z, true) ∨ StageAtom.GenericFiberDistBound T a
  | none, a => a.y.2 = false

def scaleTagged (s : InfiniteDepthScaling) (b : Bool) (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) :
    LatticeExpression (StageAtom T) :=
  x.compose_sum fun a => G.InfiniteDepthScaling.S T.dep s (G.mapConstraint (fun v => ((v, b) : TaggedVertex T)) a)

structure AlmostSuperadditive (s : InfiniteDepthScaling) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  carrier : Type
  [rankInst : CompleteValuedLattice carrier]
  value : StageAtom T → carrier
  slope : Option T.V → carrier → ℝ
  io2 : carrier → carrier → ℝ
  localDist : ArithmeticCore.Rule2 T.ι T.V → ArithmeticCore.RulePiece T.ι T.V → carrier → carrier → ℝ
  nonneg4 : ∀ x x' : LatticeExpression (StageAtom T), 0 ≤ io2 (x.eval value) (x'.eval value)
  symm2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S',
    localDist r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * ValuedLattice.rel S S'
  triangle2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'',
    localDist r f S S'' ≤ localDist r f S S' + localDist r f S' S''
  shiftLeft : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : LatticeExpression (StageAtom T)) S,
    localDist r f (x.eval value ⊔ x'.eval value) S ≤
      localDist r f (x.eval value) S + localDist r f (x'.eval value) S +
        io2 (x.eval value) (x'.eval value)
  shiftRight : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : LatticeExpression (StageAtom T)) S,
    localDist r f S (x.eval value ⊓ x'.eval value) ≤
      localDist r f S (x.eval value) + localDist r f S (x'.eval value) +
        io2 (x.eval value) (x'.eval value)
  topCondition : ∀ v (x : LatticeExpression (StageAtom T)), x.everyAtom (StageAtom.IsBounded2 T m) → atomCount x ≤ w →
    slope v (x.eval value) ≤ ε
  monotone2 : ∀ v (x x' : LatticeExpression (StageAtom T)),
    slope v (x.eval value) + slope v (x'.eval value) + io2 (x.eval value) (x'.eval value) ≤
      slope v (x.eval value ⊔ x'.eval value) + slope v (x.eval value ⊓ x'.eval value) + ε
  boundary3 : ∀ v a, StageAtom.IsBounded2 T m a → StageAtom.matchesSlot T v a → -ε ≤ slope v (value a)
  compat5 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    localDist r f (value (G.InfiniteDepthScaling.controlled_approx_of_same_point T.dep s ((r.z, true) : TaggedVertex T) {f.ϖ}
        r.θ))
      (value (G.InfiniteDepthScaling.controlled_approx_of_same_point T.dep s (0 : TaggedVertex T) {f.ϖ} (f.g + r.θ))) ≤ ε
  liouville : ∀ r ∈ T.rules, ∀ x x' : LatticeExpression (StageAtom T), x.everyAtom (StageAtom.IsBounded2 T m) →
    x'.everyAtom (StageAtom.IsBounded2 T m) → x.everyAtom (StageAtom.matchesSlot T (some r.z)) →
    x'.everyAtom (StageAtom.matchesSlot T none) → atomCount x + atomCount x' ≤ w →
    (∀ β, x.eval value ≤ value ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval value ⊔ x'.eval value) ⊓ value (G.InfiniteDepthScaling.cut2 T.dep s r.ω r.γ) ≤ x'.eval value
        →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
        ValuedLattice.rel (x.eval value) (x'.eval value) ≤
      (r.pl.map fun f => localDist r f (x.eval value) (x'.eval value)).sum -
        slope (some r.z) (x.eval value) - slope none (x'.eval value) + ε

attribute [instance] AlmostSuperadditive.rankInst

def AlmostSuperadditive.approximates {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : AlmostSuperadditive T s m dp w ε) (𝒲 : List (LatticeExpression (StageAtom T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeCoordinates.ResidueClosureModel p} (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ)
    (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)) (values3 : T.V → T.ι → ZMod (p ^
        T.n)) : Prop :=
  ∀ x ∈ 𝒲, |ValuedLattice.val (x.eval L.value) -
    ValuedLattice.val ((x.map (G.StageDatum.map fun v : TaggedVertex T => values3 v.1)).eval (G.stageSubspace ζ E σ))| ≤ atomCount x * ε

def certificateList (s : InfiniteDepthScaling) : List (LatticeExpression (StageAtom T)) := T.rules.flatMap fun r =>
  scaleTagged T s true r.S :: (scaleTagged T s true r.S ⊓ scaleTagged T s false (r.K
      T.o)) ::
    r.pl.flatMap fun f =>
      [scaleTagged T s true r.S ⊓ scaleTagged T s false f.P,
        scaleTagged T s true r.S ⊓ scaleTagged T s true (.atom (.t r.z {f.ϖ}
            r.θ))]

def hasLatticeRealization (s : InfiniteDepthScaling) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → integerLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ArithmeticCore.E.AdmissibleCoordinates T Q J q y e →
    ∃ L : AlmostSuperadditive T s m (fun v l => integerLogHeight (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeCoordinates.ResidueClosureModel p)
        (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ) (E : G.IsPlaneNorm T.dep →
            PrimeCoordinates.SampleDomain → ZMod (p ^
            T.n)),
        ¬ (p : ℤ) ∣ q * M ∧ CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) ∧ PrimeCoordinates.Uniform2 (fun ω α => E α ω) ∧
          (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, ArithmeticCore.E.scaledCongruence q ((p : ℤ) ^ T.n) (y v) (e v) (y'
              v)) →
            L.approximates T (certificateList T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

structure StandingAssumptions (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ) : Prop where
  valid2 : T.WellFormed
  hTauLe12 : ∀ l, T.τ l ≤ 1
  k_le_m : T.k ≤ m
  A_le_m : s.A ≤ m
  epsilon_le_one3 : s.ε ≤ 1
  N_le : s.N ≤ 1
  hOneLe7 : 1 ≤ m * s.N

def AlmostSuperadditive.evalScaled {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : AlmostSuperadditive T s m dp w ε) (b : Bool) (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) : L.carrier :=
  (scaleTagged T s b x).eval L.value

def realizationBound (F : ℕ → ℕ) : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ), T.WellFormed →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m → s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N →
  ∀ J : ℝ, F m ≤ J → hasLatticeRealization T s m (F m) J

def ruleSizeBounds : Prop := ∀ (T : ArithmeticCore.RuleSystem), T.WellFormed → ∀ k' : ℕ, T.k ≤ k' →
  ∀ r ∈ T.rules,
  r.S.everyAtom (Constraint.withinBounds k') ∧ (r.K T.o).everyAtom (Constraint.withinBounds k') ∧ atomCount (r.K
      T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.everyAtom (Constraint.withinBounds k') ∧ atomCount f.P ≤
      T.k ∧
    (LatticeExpression.atom (Constraint.t r.z {f.ϖ} r.θ) : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)).everyAtom
        (Constraint.withinBounds k')

def scaledAtomCountBound : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ), StandingAssumptions T s m →
  ∀ (b : Bool) (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)), atomCount (scaleTagged T s b x) ≤ 7 * m ^ 2 * atomCount x

def ruleShapeStatement : Prop := ∀ (T : ArithmeticCore.RuleSystem), T.WellFormed → ∀ r ∈ T.rules,
  atomCount (r.K T.o) = 1 + (r.pl.map fun f => atomCount f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.everyAtom (fun a => a.withinBounds T.k ∧ a.Support2 T.small) ∧
    (Constraint.t T.o {f.ϖ} (f.g + r.θ) : ArithmeticCore.Constraint T.ι
        T.V).withinBounds T.k

def untaggedAtomsAdmissible : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ), StandingAssumptions T s m →
  ∀ x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V), x.everyAtom
      (fun a => a.withinBounds T.k ∧ a.Support2 T.small) →
    (scaleTagged T s false x).everyAtom (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.matchesSlot T none a)

def taggedAtomAdmissible : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ), StandingAssumptions T s m →
  ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ), (Constraint.t z U θ : ArithmeticCore.Constraint T.ι
      T.V).withinBounds T.k →
    (scaleTagged T s true (.atom (.t z U θ))).everyAtom
      (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.matchesSlot T (some z) a)

def certificateListBounds : Prop := ∀ (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (m : ℕ), StandingAssumptions T s m →
  (∀ x ∈ certificateList T s, x.everyAtom (StageAtom.IsBounded2 T m) ∧ atomCount x ≤ 35 * m ^ 3) ∧
  ((certificateList T s).map atomCount).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, scaleTagged T s true r.S ∈ certificateList T s ∧
    (scaleTagged T s true r.S ⊓ scaleTagged T s false (r.K T.o)) ∈ certificateList T s ∧
    ∀ f ∈ r.pl, (scaleTagged T s true r.S ⊓ scaleTagged T s false f.P) ∈ certificateList T s ∧
      (scaleTagged T s true r.S ⊓ scaleTagged T s true (.atom (.t r.z {f.ϖ}
          r.θ))) ∈ certificateList T s

def certificateListBounds_of_components : Prop := scaledAtomCountBound → untaggedAtomsAdmissible → taggedAtomAdmissible →
  ruleShapeStatement → ruleSizeBounds → certificateListBounds

end ArithBounds.LatticeRealization
