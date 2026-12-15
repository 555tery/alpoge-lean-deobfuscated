/- Reading edition
States the propositions of the level-bound argument, including root rescaling, power
series lifting, tangent dichotomies and existence, height bounds, and the recursive tower
bound with its explicit comparison.
-/

import P.ExplicitBounds.T.TangentDeterminantAndLevelBounds
import P.AdditionalResults.T.TowerBoundAbcStatements
import P.ExplicitBounds.S.SumProductCoordinateElimination
import P.ExplicitBounds.T.TerminalSumProductHeightBound

section

open scoped BigOperators
noncomputable section

def StatementData.explicitTowerBound : Prop := ∀ d n : ℕ,
  SharpInequalityAt2 d (1 / (n + 1)) (expTower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace ArithBounds.ProjectiveEstimates.LevelBounds
open MvPolynomial NumberField

def scaledLeftCoordinate {X b s r d : ℕ} {a : Fin d → ℚ} (S : Construction6.SumProductState X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def simpleRootRescaling : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : Construction6.SumProductState X b s r a), 2 ≤ X →
    r ≤ b →
  ∃ S' : Construction6.SumProductState X ((b + 2) ^ 3) s r a, S'.leftCoordinates = S.leftCoordinates ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.leftCoordinates).toRingHom (scaledLeftCoordinate S' i) ≠ 0

def powerSeriesHensel : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
    (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 → ∃ η : PowerSeries L, G.eval η = 0 ∧
        PowerSeries.constantCoeff η = y

def IntegralElimination : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ Construction6.HasSmallCoefficientsAndDegree X b (G i)) →
    Construction6.Small2 X b P → ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧
      Construction6.HasSmallCoefficientsAndDegree X ((b + 2) ^ 16 ^ (r + 1)) R ∧ ∀ (A : Type) [CommRing A] (t : Fin s → A)
        (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
            R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def polynomialHeightBound : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (P : MvPolynomial (Fin d) ℤ), Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e →
    ArithBounds.coeffL1Norm P ≤ X ^ b → Height.logHeight₁ (aeval (Construction6.charpolyCoefficients d x₀) P) ≤
        e * d ^ 2 * (StatementData.ht x₀ + 1) + b * Real.log X

def restrictionInheritsBound : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ)
  (V : Matrix σ ι' ℚ) (G G' : ℝ), G' ≤ G → DeterminantValuationBound (x ∘ f) (V.submatrix id f) G →
      DeterminantValuationBound x V G'

def tangentCoefficient {X b s r d : ℕ} {a : Fin d → ℚ} (S : Construction6.SumProductState X b s r a) (w : Fin s → Fin r
    → ℚ)
    (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def isTangentSolution {X b s r d : ℕ} {a : Fin d → ℚ} (S : Construction6.SumProductState X b s r a) (w : Fin s → Fin r → ℚ) :
    Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.leftCoordinates).toRingHom (scaledLeftCoordinate S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.leftCoordinates).toRingHom (scaledLeftCoordinate S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.leftCoordinates (pderiv c P) * scaledLeftCoordinate S i ^ k) = 0

def tangentDichotomy : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : Construction6.SumProductState X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → isTangentSolution S w →
    (∀ i, Construction6.Small2 2 c (ξ i)) → Construction6.HasSmallRelation2 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d +
        1)) S.leftCoordinates ∨
        FormalArcsThroughPoint ξ a (Matrix.of (tangentCoefficient S w))

def tangentSystemExistence : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : Construction6.SumProductState X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → isTangentSolution S w →
      (∀ i, Construction6.Small2 2 c (ξ i)) →
  (∀ i, S.leftCoordinates i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ)
      (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'),
        0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, Construction6.Small2 X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧
        aeval x (ProjectiveEstimates.OrderedLevels.dependentJacobianDet ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    TangentKernelBasis ρ x V ∧ (∀ i, x (.inl i) = S.leftCoordinates i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l,
        aeval a (pderiv l (ξ i)) * tangentCoefficient S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ ArithBounds.coeffL1Norm P ≤ X ^ (c + 3 * b + 1) ∧
        x l = aeval a P

def levelParameter (d n L : ℕ) : ℕ := levelExponent3 (factorialSixthPowerBound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def ForwardStep : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : Construction6.SumProductState X (2 ^ 2 ^ L) s r (Construction6.charpolyCoefficients d x₀)), Module.finrank ℚ F = d → x₀ ≠
      0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → StatementData.ht x₀ / (n + 2) ≤
      StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ levelParameter d n L : ℕ) * Real.log X ≤ StatementData.ht x₀ →
  Construction6.hasSmallHeightRelation (2 ^ 2 ^ levelParameter d n L) m (StatementData.ht x₀) S.leftCoordinates

def LiftingImplication : Prop := powerSeriesHensel → IntegralElimination → tangentDichotomy
def TangentHeightStepOfEstimates : Prop := simpleRootRescaling → tangentDichotomy → tangentSystemExistence →
    polynomialHeightBound → restrictionInheritsBound → LevelPolynomials →
    LevelBoundsAllLevels → ForwardStep

def heightRecursion (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => Construction6.sumProductHeightFactor (2 ^ 2 ^ L)
  | s + 1, L => (4 * heightRecursion d n s (levelParameter d n L + 6) + 2) ^ 2 ^ 2 ^ levelParameter d n L

def sharp_inequality_all_degrees (d n : ℕ) : ℕ := heightRecursion d n d (d + n + 2)

def SharpInequalityReduction : Prop := Construction6.SumProductStateReduction2
    Construction6.SumProductStateReduction2.stateReductionBound →
    Construction6.TerminalStateHeightBound Construction6.sumProductHeightFactor →
  Construction6.SumProductStateAndRelationMonotonicity → ForwardStep → ∀ d n : ℕ,
      StatementData.SharpInequalityAt2 d (1 / (n + 1)) (sharp_inequality_all_degrees d n)

def towerBoundComparison : Prop := ∀ d n : ℕ,
  sharp_inequality_all_degrees d n ≤ StatementData.expTower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end ArithBounds.ProjectiveEstimates.LevelBounds
