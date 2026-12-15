/- Reading edition
Defines the sequence of stage submodules and formulates bounded monomial decomposition,
first stage membership, numerator power membership and numerator weight conditions.
-/

import P.NumberFields.R.ReducedProductAndLeadPowerConditions
import P.NumberFields.S.SplitBinaryGraphWitnessConditions

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.Gadget (rootAuxiliaryProductSpace initialNumeratorDegree numeratorPower annihilatingPolynomialDegreeBound stageThreshold)
open ArithmeticCore.Gadget.MonicPolynomialData (RootConstraintClosedUnderWeightedComponents)

def stageSubmodule3 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : ResidueClosureWittVectors p) (θ : Fin n → ResidueClosureWittVectors p) (s₀ n₀ M : ResidueClosureWittVectors p)
    (τ : Constraint r → ℝ) : ℕ → Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)) :=
  wittNullSpace p (m + 1) k (auxiliaryPolynomialSystem r (numeratorPower q m) (splitBinaryForm g₀ θ) s₀ n₀ M) (stageVariable r) (stageOrder q s l m κ) τ
    (stageThreshold 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r))

def BoundedMonomialDecomposition : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 → h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (Constraint r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X Constraint.denominatorVar ^ δ = aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h * Q₁ + X Constraint.denominatorVar ^ G * Q₂ +
        (X Constraint.bezoutFirst * X Constraint.denominatorVar + X Constraint.bezoutSecond * X Constraint.numeratorVar - C c) * Q₃

def MainMembershipStatement : Prop := RootConstraintClosedUnderWeightedComponents → DiscountedWeightBound → FirstStageMembership2 → frobeniusRelationsMembership → SecondStageMembership2 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : ResidueClosureWittVectors p) (θ : Fin q → ResidueClosureWittVectors p) (s₀ n₀ M : ResidueClosureWittVectors p), IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) h ∈ rootAuxiliaryProductSpace p (PrimeCoordinates.PrimeFieldClosure p) m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
    wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar ^ initialNumeratorDegree q s l m * aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) ∈
      (stageSubmodule3 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        relationSubmodule2 p (PrimeCoordinates.PrimeFieldClosure p) r m k (wittRelationPolys p (PrimeCoordinates.PrimeFieldClosure p) r (numeratorPower q m) g₀ θ s₀ n₀ M)) *
      weightAtMost p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) 1 ((annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 : ℕ) : ℝ)

def NumeratorPowerMembership : Prop := frobeniusRelationsMembership → BoundedMonomialDecomposition →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : ResidueClosureWittVectors p) (θ : Fin q → ResidueClosureWittVectors p) (s₀ n₀ M : ResidueClosureWittVectors p), IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar ^ (initialNumeratorDegree q s l m + δ)) ∈
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar) ^ stageOrder q s l m κ 1} ⊔
        relationSubmodule2 p (PrimeCoordinates.PrimeFieldClosure p) r m k (wittRelationPolys p (PrimeCoordinates.PrimeFieldClosure p) r (numeratorPower q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
          {wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar ^ initialNumeratorDegree q s l m * aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h)}) *
      weightAtMost p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) 1 ((annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 : ℕ) : ℝ)

def NumeratorPowerWeightBounds : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (δ : ℕ), δ ≤ κ →
    ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
      wittFrobeniusSubstitution p (auxVarDepth r m) K (X Constraint.denominatorVar ^ (initialNumeratorDegree q s l m + δ)) ∈ weightAtMost p (auxVarDepth r m) K 1 (annihilatingPolynomialDegreeBound 1 q r s l m κ : ℝ) ∧
      wittFrobeniusSubstitution p (auxVarDepth r m) K (X Constraint.denominatorVar ^ (initialNumeratorDegree q s l m + δ)) ∈
        weightAtMost p (auxVarDepth r m) K τ (stageThreshold 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r) 1)

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
