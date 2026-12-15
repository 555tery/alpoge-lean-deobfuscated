/- Reading edition
Defines the stage degree bound as a fraction of the instance size, the relation
polynomials for a product of linear factors, and the propositions describing successive
stage membership conclusions.
-/

module
public import P.Arithmetic.W.WittPerturbationAndDivisibilityStatements
public import P.Arithmetic.A.AuxiliaryIdealAndEmbeddingStatements
public import P.Arithmetic.O.OmittedLinearFactorSpanningStatement

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

def stageDegreeBound (q r s l m κ : ℕ) : ℕ := annihilatingPolynomialDegreeBound 1 q r s l m κ / 16

def wittRelationPolys (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r K' : ℕ) {q : ℕ} (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) : Fin 5 → MvPolynomial (Constraint r) (WittVector p K) :=
  constraintPolynomial (WittVector p K) r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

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
          weightAtMost p (auxVarDepth r m) K 1 (2 * stageDegreeBound q r s l m κ : ℝ)

def MainMembershipStatement : Prop := SecondStageMembership2 → RootConstraintClosedUnderWeightedComponents → DiscountedWeightBound → FirstStageMembership2 → frobeniusRelationsMembership → copyEmbeddingProperties →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → annihilatingPolynomialDegreeBound d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : WittSplittingData p (PrimeCoordinates.PrimeFieldClosure p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ ∧
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (h i) ∈
        rootAuxiliaryProductSpace p (PrimeCoordinates.PrimeFieldClosure p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s (δ i)) →
    ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
    wittFrobeniusSubstitution p (constraintDepth d r m) _ (stageProduct2 (PrimeCoordinates.PrimeFieldClosure p) d r (initialNumeratorDegree q s l m) (stageVanishingOrder d q s l m κ) h δ 0) ∈
      (constraintNullSubmodule p (PrimeCoordinates.PrimeFieldClosure p) d r m k (L.differenceChartEquations r (numeratorPower q m)) τ (stageThreshold d q r s l m κ τ)
          (stageVanishingOrder d q s l m κ) 1 ⊔
        productRelationSpace p (PrimeCoordinates.PrimeFieldClosure p) d r m k (L.differenceChartEquations r (numeratorPower q m))) *
      weightAtMost p (constraintDepth d r m) _ 1 ((annihilatingPolynomialDegreeBound d q r s l m κ / 2 : ℕ) : ℝ)

end ArithmeticCore.Gadget.MonicPolynomialData
