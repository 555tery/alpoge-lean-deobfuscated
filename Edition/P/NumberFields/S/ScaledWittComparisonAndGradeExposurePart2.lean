/- Reading edition
Defines scaled lattice evaluations and relative mass, and formulates reductions connecting
Witt comparisons, lattice realizations, grade exposure and Frobenius data with prescribed
sizes.
-/

import P.Arithmetic.A.AllLevelsApproximationAssembly
import P.Arithmetic.L.LiftedConstraintLatticeModels
import P.Arithmetic.S.ScaleHypothesisParameterChoice
import P.NumberFields.W.WittFrameFiltrationEstimatesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField ArithmeticCore.E ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} (ξ : WittFrameCombination W n) (Z : A → SampleDomain →
      ZMod (p ^ n)) (w : G.IsPlaneNorm dep → A → ResidueClosureWittVectors p) (σ : ℝ)
def stageSubmodule2 (x : G.StageDatum dep (ι → ResidueClosureWittVectors p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.survives dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
def evalScaledStage (s : InfiniteDepthScaling) {V : Type} (y : V → ι → ResidueClosureWittVectors p) (x :
    LatticeExpression (Constraint ι V)) : W.M.Sub Unit :=
  (x.compose_sum fun a => G.InfiniteDepthScaling.S dep s (G.mapConstraint y a)).eval (stageSubmodule2 ξ Z w σ)
def scaledRelativeMass (s : InfiniteDepthScaling) : ℝ :=
  ValuedLattice.rel ((G.InfiniteDepthScaling.M dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ Z w σ))
    ((G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ Z w σ))
end Values

def scaledWittComparisonBound (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : InfiniteDepthScaling, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (ζ : PrimePowerCombination W n)
        (ξ : WittFrameCombination W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (w : G.IsPlaneNorm dep →
          A → ResidueClosureWittVectors p) {V : Type}
      (y : V → ι → ResidueClosureWittVectors p), AuxiliaryEstimates ζ ξ (σ ^ 2) l → Uniform2 (fun ω α =>
          Z α ω) → IsFrame2 (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * scaledRelativeMass ξ Z w σ s ∧ ∀ x x' : LatticeExpression (Constraint ι V),
          x.everyAtom (Constraint.withinBounds k) → x'.everyAtom (Constraint.withinBounds k) →
        atomCount x + atomCount x' ≤ k →
        |ValuedLattice.rel (evalScaledStage ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (evalScaledStage ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          scaledRelativeMass ξ Z w σ s * normalizedDimensionGain p dep (s.N * σ) y x x'| ≤ 1 / k * scaledRelativeMass ξ Z w σ s

def PrimeApproximationForRuleSystem (F : Type) [Field F] [NumberField F] (T : RuleSystem) (s : InfiniteDepthScaling)
    (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → logNorm2 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleRuleCoordinates T Q J q M y e →
    ∃ L : LatticeModel2 T s m (fun v l => logNorm2 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeCoordinates.ResidueClosureModel p) (ζ :
          PrimePowerCombination W T.n) (ξ : WittFrameCombination W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* ResidueClosureWittVectors p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A →
            SampleDomain → ZMod (p ^ T.n))
        (w : G.IsPlaneNorm T.dep → A → ResidueClosureWittVectors p), p ≠ q ∧ IsUnit (τ M) ∧
            AuxiliaryEstimates ζ ξ (σ ^ 2) l ∧ Uniform2 (fun ω α => Z α ω) ∧
        IsFrame2 (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → ResidueClosureWittVectors p, (∀ v l, (q : ResidueClosureWittVectors p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ cmFieldPropertiesProof T s, |ValuedLattice.val (x.eval L.val) -
            ValuedLattice.val ((x.map (G.StageDatum.map fun v : CoordinateFamily T => y' v.1)).eval (stageSubmodule2 ξ Z w σ))| ≤
              atomCount x * (1 / (1200 * (m : ℝ) ^ 6))

def UniformPrimeApproximation (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : RuleSystem) (s : InfiniteDepthScaling) (m : ℕ) (J : ℝ),
      satisfiesStageHypotheses T s m → hasAtMostOnePlacement T →
    parameterBound4 (P m) F ≤ J → PrimeApproximationForRuleSystem F T s m (P m) J

def CombinedRuleSystemReduction : Prop := ∀ D P : ℕ → ℕ, scaledWittComparisonBound D → UniformPrimeApproximation P →
    UniformGradeExposure (importedConstantM D P)

open Classical in
def combinationSystemExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → PrimeCoordinates.upperWindow η l ≤ PrimeCoordinates.lo η l') → 7 ≤ p →
    ∃ 𝒥 : PrimeCoordinates.CombinationSystem W n η Λ, (𝒥.SatisfiesFiberIdentity ∧ primePowerApproximationStatement 𝒥) ∧
        ∀ l : Λ, ∃ S : PrimeCoordinates.ImportedHeightTransferSite W n l η,
      E.PreliminaryApproximation.hasLevelRealization S ∧ ∀ (j : Fin n) E, Uniform2 E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.shiftIncrement (S.T.G (j + 1) E)

def frobeniusDataWithWittEstimates : Prop :=
  ∀ {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
      10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.PrimeLifting.levelParameter2 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : FrobeniusData d n, ParameterSet S (E.PrimeLifting.levelParameter2 n) J t ∧
        ContainsSpecialLinear2 n (E.PrimeLifting.levelParameter2 n) (E.PrimeLifting.levelParameter2 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, WittFrameCombination (p := P) (A.res P) n, ∀ P ∈ S.W, AuxiliaryEstimates (S.ζ' P) (ξ P) S.κ' S.lam

def combinationToFrobeniusReduction : Prop := combinationSystemExistence → frobeniusDataWithWittEstimates

end ArithmeticCore.NumberFields
