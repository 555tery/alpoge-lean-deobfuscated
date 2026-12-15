/- Reading edition
Formulates the tangent system, elimination and height estimates needed for a forward step,
and defines recursive bounds for the sharp inequality in every degree.
-/

module
public import P.Arithmetic.T.TangentHeightGapStatements
public import P.Arithmetic.Z.ZeroCoordinateHeightEstimate
public import P.Arithmetic.Q.QuantitativeBoundedRelationDescent
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

open scoped BigOperators
noncomputable section

def StatementData.explicitTowerBound : Prop := ∀ d n : ℕ,
  SharpInequalityAt2 d (1 / (n + 1)) (expTower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace ArithmeticCore.One
open MvPolynomial NumberField ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

def scaledDependentCoord {X b s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def SimpleRootReduction : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : SumProductState X b s r a), 2 ≤ X → r ≤ b →
  ∃ S' : SumProductState X ((b + 2) ^ 3) s r a, S'.leftCoordinateMap = S.leftCoordinateMap ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.leftCoordinateMap).toRingHom (scaledDependentCoord S' i) ≠ 0

def PowerSeriesSimpleRootLifting : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 → (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y

def BoundedMonicRelationForEvaluation : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ SmallUnivariate X b (G i)) → Small2 X b P →
    ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧ SmallUnivariate X ((b + 2) ^ 16 ^ (r + 1)) R ∧
      ∀ (A : Type) [CommRing A] (t : Fin s → A) (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
        R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def CharpolyCoeffEvaluationHeightBound : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (P : MvPolynomial (Fin d) ℤ),
  Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e → coeffNatAbsSum5 P ≤ X ^ b →
    Height.logHeight₁ (aeval (lmulCharpolyCoeffs d x₀) P) ≤ e * d ^ 2 * (StatementData.ht x₀ + 1) + b * Real.log X

def TangentHeightMonotonicity : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ) (V : Matrix σ ι' ℚ) (G G' : ℝ),
  G' ≤ G → HasHeightGap (x ∘ f) (V.submatrix id f) G → HasHeightGap x V G'

def tangentVector {X b s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) (w : Fin s → Fin r → ℚ) (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def IsImplicitDerivative {X b s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) (w : Fin s → Fin r → ℚ) : Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.leftCoordinateMap).toRingHom (scaledDependentCoord S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.leftCoordinateMap).toRingHom (scaledDependentCoord S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.leftCoordinateMap (pderiv c P) * scaledDependentCoord S i ^ k) = 0

def SmallAuxPolynomialOrFormalTangentLifts : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : SumProductState X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → IsImplicitDerivative S w → (∀ i, Small2 2 c (ξ i)) →
    HasBoundedRelation X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.leftCoordinateMap ∨ IsHeightRelation ξ a (Matrix.of (tangentVector S w))

def BoundedTangentCoordinateExtension : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : SumProductState X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → IsImplicitDerivative S w → (∀ i, Small2 2 c (ξ i)) →
  (∀ i, S.leftCoordinateMap i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ) (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'), 0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, Small2 X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧ aeval x (ArithmeticCore.V.FourPointHypotheses.jacobian5 ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    IsNormalizedTangentFrame ρ x V ∧ (∀ i, x (.inl i) = S.leftCoordinateMap i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * tangentVector S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ coeffNatAbsSum5 P ≤ X ^ (c + 3 * b + 1) ∧ x l = aeval a P

def factorialTowerBound (d n L : ℕ) : ℕ := towerExponent (factorialBound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def ForwardStep : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : SumProductState X (2 ^ 2 ^ L) s r (lmulCharpolyCoeffs d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r = d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → StatementData.ht x₀ / (n + 2) ≤ StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ factorialTowerBound d n L : ℕ) * Real.log X ≤ StatementData.ht x₀ →
  IsTranslationBound (2 ^ 2 ^ factorialTowerBound d n L) m (StatementData.ht x₀) S.leftCoordinateMap

def FormalTangentLiftDichotomyReduction : Prop := PowerSeriesSimpleRootLifting → BoundedMonicRelationForEvaluation → SmallAuxPolynomialOrFormalTangentLifts
def ForwardStepFromInputs : Prop := SimpleRootReduction → SmallAuxPolynomialOrFormalTangentLifts → BoundedTangentCoordinateExtension → CharpolyCoeffEvaluationHeightBound → TangentHeightMonotonicity → InvariantTangentHeightBound → TowerExponentBound → ForwardStep

def parameterBound4 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => heightExponent (2 ^ 2 ^ L)
  | s + 1, L => (4 * parameterBound4 d n s (factorialTowerBound d n L + 6) + 2) ^ 2 ^ 2 ^ factorialTowerBound d n L

def sharpInequalityBound (d n : ℕ) : ℕ := parameterBound4 d n d (d + n + 2)

def TowerHeightBound : Prop := BoundedRelationDescent QuantitativeMatrixDescent.relationHeightExponent → HeightGrowthStatement heightExponent → SumProductMonotone → ForwardStep →
  ∀ d n : ℕ, StatementData.SharpInequalityAt2 d (1 / (n + 1)) (sharpInequalityBound d n)

def SharpBoundLeTripleTower : Prop := ∀ d n : ℕ,
  sharpInequalityBound d n ≤ StatementData.expTower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end ArithmeticCore.One
