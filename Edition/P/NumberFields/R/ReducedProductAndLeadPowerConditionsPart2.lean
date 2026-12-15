/- Reading edition
Defines the reduced exponent product and formulates the beta weight discount, reduced
product membership and lead power decomposition conditions for auxiliary polynomials.
-/

import P.NumberFields.L.LocalWittApproximationConditionsPart2
import P.Arithmetic.F.FirstStageStatementsAndDegreeBound

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.Gadget (rootConstraintSpace rootAuxiliaryProductSpace initialNumeratorDegree betaWeightDiscount initialVanishingOrder numeratorPower auxiliaryDegreeAllowance annihilatingPolynomialDegreeBound)
open ArithmeticCore.Gadget.MonicPolynomialData (BoundedWittInverseNumerator WittArithmeticWeightBounds LowWeightTaylorWeightBound RootConstraintClosedUnderWeightedComponents frobeniusWeight2 stageDegreeBound)
open ArithmeticCore.Gadget (HomogeneousFactorDecomposition)
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

def auxMonomialProduct (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (Constraint r) K := ∏ j, X (Constraint.coordinateSubmodule j) ^ (ex r j - 1)

def DiscountedWeightBound : Prop := BoundedWittInverseNumerator → WittArithmeticWeightBounds → TaylorStepMembership → LowWeightTaylorDivisibility → LowWeightTaylorWeightBound → WeightBoundAfterFactorRemoval →
  HomogeneousFactorDecomposition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : CoordPolynomial K (constantDepth 2 (m + 1))) (N₀ : ℕ),
    P ∈ rootConstraintSpace p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (frobeniusWeight2 p (constantDepth 2 (m + 1))) N₀ →
    ∃ CoordinateFamily : CoordPolynomial K (auxVarDepth r m),
      liftedVariable p K r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m * ev K _ (wittVariablePair p K r m) P -
          liftedVariable p K r m Constraint.beta ^ betaWeightDiscount r s l m * CoordinateFamily ∈
        relationSubmodule2 p K r m k (wittRelationPolys p K r (numeratorPower q m) g₀ θ s₀ n₀ M) *
          weightAtMost p (auxVarDepth r m) K 1 (stageDegreeBound q r s l m κ : ℝ) ∧
      CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) K 1 (stageDegreeBound q r s l m κ : ℝ) ∧
      ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
        CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) K τ
          ((initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ - betaWeightDiscount r s l m * τ Constraint.beta)

def FirstStageMembership2 : Prop := BoundedWittInverseNumerator → WittArithmeticWeightBounds → TaylorStepMembership → LowWeightTaylorDivisibility → DistinctPowerProductDivisibility → HomogeneousFactorDecomposition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : CoordPolynomial K (constantDepth 2 (m + 1))) (N₀ : ℕ),
    P ∈ rootConstraintSpace p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (frobeniusWeight2 p (constantDepth 2 (m + 1))) N₀ →
    ev K _ (wittVariablePair p K r m) P ∈
      (Submodule.span K {wittFrobeniusSubstitution p (auxVarDepth r m) K (auxMonomialProduct K r) ^ initialVanishingOrder s l m} ⊔
          relationSubmodule2 p K r m k (wittRelationPolys p K r (numeratorPower q m) g₀ θ s₀ n₀ M)) *
        weightAtMost p (auxVarDepth r m) K 1 (stageDegreeBound q r s l m κ : ℝ)

def SecondStageMembership2 : Prop := RootConstraintClosedUnderWeightedComponents → DiscountedWeightBound → FirstStageMembership2 → frobeniusRelationsMembership →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    wittFrobeniusSubstitution p _ K h ∈ rootAuxiliaryProductSpace p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (CoordinateFamily A : Fin n → CoordPolynomial K (auxVarDepth r m)),
      liftedVariable p K r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m *
            wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) -
          ∑ j, liftedVariable p K r m Constraint.beta ^ betaWeightDiscount r s l m * CoordinateFamily j * A j ∈
        relationSubmodule2 p K r m k (wittRelationPolys p K r (numeratorPower q m) g₀ θ s₀ n₀ M) *
          weightAtMost p (auxVarDepth r m) K 1 (2 * stageDegreeBound q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ weightAtMost p (auxVarDepth r m) K 1 κ ∧ CoordinateFamily j ∈ weightAtMost p (auxVarDepth r m) K 1 (2 * stageDegreeBound q r s l m κ : ℝ) ∧
        (∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
          CoordinateFamily j ∈ weightAtMost p (auxVarDepth r m) K τ
            ((initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ - betaWeightDiscount r s l m * τ Constraint.beta)) ∧
        CoordinateFamily j ∈ (Submodule.span K {liftedVariable p K r m Constraint.lead ^ initialVanishingOrder s l m} ⊔
            relationSubmodule2 p K r m k (wittRelationPolys p K r (numeratorPower q m) g₀ θ s₀ n₀ M)) *
          weightAtMost p (auxVarDepth r m) K 1 (4 * stageDegreeBound q r s l m κ : ℝ)

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
