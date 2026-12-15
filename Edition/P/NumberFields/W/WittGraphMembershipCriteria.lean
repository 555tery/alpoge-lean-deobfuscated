/- Reading edition
Defines the auxiliary Witt graph and combines root approximation, divisibility, weight
bounds, and polynomial decomposition criteria to establish second-stage null space
membership.
-/

import P.NumberFields.G.GraphWittFamilyHeightSetup
import P.Arithmetic.W.WittEvaluationWeightsAndScaling
import P.NumberFields.W.WittNullSpaceAuxiliaryConditions
import P.Arithmetic.I.IteratedWeightedNullMembership

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

abbrev Constraint (r : ℕ) : Type := witnessIndex r

namespace Constraint
variable {r : ℕ}
abbrev denominatorVar : Constraint r := .inl 0
abbrev numeratorVar : Constraint r := .inl 1
abbrev beta : Constraint r := .inl 2
abbrev middleVar : Constraint r := .inl 3
abbrev zeta : Constraint r := .inl 4
abbrev extraVar : Constraint r := .inl 5
abbrev combined_hypotheses : Constraint r := .inl 6
abbrev lead : Constraint r := .inl 7
abbrev bezoutFirst : Constraint r := .inl 8
abbrev bezoutSecond : Constraint r := .inl 9
abbrev coordinateSubmodule (j : Fin (r ^ 2 + 1)) : Constraint r := .inr j
end Constraint

abbrev auxVarDepth (r m : ℕ) : Constraint r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def evaluatedRelations (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) :
    CoordinateFamily p (Fin 5) (CoordPolynomial K (auxVarDepth r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (wittVariables p (auxVarDepth r m) K) (ρ j)

def auxiliaryRelationSpace (k : ℕ) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) :
    Submodule K (CoordPolynomial K (auxVarDepth r m)) :=
  relationSpace p K (m + 1) k (evaluatedRelations p K r m ρ)

def liftedVariable (y : Constraint r) : CoordPolynomial K (auxVarDepth r m) := wittFrobeniusSubstitution p (auxVarDepth r m) K (X y)

def binaryWittVariables : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) :=
  ![wittVariables p (auxVarDepth r m) K Constraint.denominatorVar, wittVariables p (auxVarDepth r m) K Constraint.numeratorVar]

def splitGraphRelations (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (Constraint r) (WittVector p K) :=
  auxiliaryPolynomialSystem r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def evalAuxiliaryBinaryForm (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (CoordPolynomial K (auxVarDepth r m)) :=
  eval₂ (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (binaryWittVariables p K r m) G

def rootCofactor {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (CoordPolynomial K (auxVarDepth r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar - WittVector.map C (θ w) * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar)

end

def binaryWeightBound (q r : ℕ) (τ : Constraint r → ℝ) : ℝ :=
  max (τ Constraint.denominatorVar) (max (τ Constraint.numeratorVar) ((r * τ Constraint.beta + τ Constraint.middleVar) / q))

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.SquarefreeHomogeneousForm (movingDerivativeSupportSpace)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (lowWeightTaylorSum frobeniusRootMatrix wittDegreeWeight)

def MovingDerivativeDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (I : WittMultiIndex (constantDepth 2 (m + 1))) (y : Constraint r)
    (L U : WittVector p (CoordPolynomial K (auxVarDepth r m)))
    (N : ℕ), P ∈ movingDerivativeSupportSpace p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * indexWeight p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (U.coeff j).vars) →
    ∃ R : CoordPolynomial K (auxVarDepth r m),
      ev K (constantDepth 2 (m + 1)) ![L, WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U]
          (D p K I P) =
        liftedVariable p K r m y ^ N * R

def WeightBoundAfterFactorRemoval : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r) (N : ℕ)
      (Q R : CoordPolynomial K (auxVarDepth r m))
    (ω : Constraint r → ℝ) (γ : ℝ), Q = liftedVariable p K r m y ^ N * R → Q ∈ weightAtMost p (auxVarDepth r m) K ω γ →
    R ∈ weightAtMost p (auxVarDepth r m) K ω (γ - N * ω y)

def DistinctPowerProductDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → Constraint r) (N : Fin n → ℕ)
    (Q : CoordPolynomial K (auxVarDepth r m)), Function.Injective y → (∀ j, ∃ R, Q = liftedVariable p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, liftedVariable p K r m (y j) ^ N j) * R

def LowWeightTaylorRemainderBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ)
      (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : CoordPolynomial K (constantDepth 2 (m + 1)))
    (x : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)))
    (w : WittVector p (CoordPolynomial K (auxVarDepth r m))) (D' Λ Γ : ℝ),
    P ∈ weightAtMost p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w]) P -
        lowWeightTaylorSum p K m P x ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] ∈
      auxiliaryRelationSpace p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 ((Λ + Γ) * D')

def TruncatedRootCofactorIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (CoordPolynomial K (auxVarDepth r m))),
    WittVector.truncate (m + 1) (rootCofactor p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          wittVariables p (auxVarDepth r m) K Constraint.numeratorVar) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p
            ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) +
          evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def TaylorStepMembership2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) (j₀ : Fin 5)
    (c' : WittVector p K)
    (Y w : WittVector p (CoordPolynomial K (auxVarDepth r m))) (P : CoordPolynomial K (constantDepth 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (rootCofactor p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
        WittVector.map C c' * evaluatedRelations p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (wittDegreeWeight p (constantDepth 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤
        Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        wittVariables p (auxVarDepth r m) K Constraint.denominatorVar).coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p
        ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) + Y * w).coeff j ∈ weightAtMost p (auxVarDepth r m) K 1
                (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m)) →
    (rootCofactor p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (binaryWittVariables p K r m) P -
        ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          lowWeightTaylorSum p K m P
            ![WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                wittVariables p (auxVarDepth r m) K Constraint.denominatorVar,
              WittVector.map C (θ v) * (WittVector.teichmuller p
                  ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) + Y * w]
            ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] ∈
      auxiliaryRelationSpace p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def LowWeightTaylorDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (y : Constraint r) (L U : WittVector p (CoordPolynomial K (auxVarDepth r m)))
    (E' : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m))) (N : ℕ), P ∈ movingDerivativeSupportSpace p K m θ e g → (N : ℝ) ≤
        g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (U.coeff j).vars) →
    ∃ R, lowWeightTaylorSum p K m P ![L, WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U] E' =
        liftedVariable p K r m y ^ N * R

def frobeniusRelationsMembership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    wittFrobeniusSubstitution p (auxVarDepth r m) K (map (frobeniusRootMatrix p K m) (ρ j)) ∈ auxiliaryRelationSpace p K r m k ρ

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.SquarefreeHomogeneousForm (rootConstraintSpace rootAuxiliaryProductSpace initialNumeratorDegree betaWeightDiscount initialVanishingOrder numeratorPower auxiliaryDegreeAllowance annihilatingPolynomialDegreeBound)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (BoundedWittInverseNumerator WittArithmeticWeightBounds LowWeightTaylorWeightBound RootConstraintClosedUnderWeightedComponents wittDegreeWeight stageDegreeBound)
open ArithmeticCore.SquarefreeHomogeneousForm (HomogeneousFactorDecomposition)
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

def reducedExponentProduct (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (Constraint r) K :=
  ∏ j, X (Constraint.coordinateSubmodule j) ^ (ex r j - 1)

def BetaDiscountedApproximation : Prop := BoundedWittInverseNumerator → WittArithmeticWeightBounds → TaylorStepMembership2 → LowWeightTaylorDivisibility → LowWeightTaylorWeightBound →
    WeightBoundAfterFactorRemoval →
  HomogeneousFactorDecomposition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : CoordPolynomial K (constantDepth 2 (m + 1))) (N₀ : ℕ),
    P ∈ rootConstraintSpace p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (wittDegreeWeight p (constantDepth 2 (m + 1))) N₀ →
    ∃ CoordinateFamily : CoordPolynomial K (auxVarDepth r m),
      liftedVariable p K r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m * ev K _ (binaryWittVariables p K r m) P -
          liftedVariable p K r m Constraint.beta ^ betaWeightDiscount r s l m * CoordinateFamily ∈
        auxiliaryRelationSpace p K r m k (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) *
          weightAtMost p (auxVarDepth r m) K 1 (stageDegreeBound q r s l m κ : ℝ) ∧
      CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) K 1 (stageDegreeBound q r s l m κ : ℝ) ∧
      ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
        CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) K τ
          ((initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ - betaWeightDiscount r s l m * τ Constraint.beta)

def ReducedProductMembership : Prop := BoundedWittInverseNumerator → WittArithmeticWeightBounds → TaylorStepMembership2 → LowWeightTaylorDivisibility → DistinctPowerProductDivisibility →
    HomogeneousFactorDecomposition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : CoordPolynomial K (constantDepth 2 (m + 1))) (N₀ : ℕ),
    P ∈ rootConstraintSpace p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (wittDegreeWeight p (constantDepth 2 (m + 1))) N₀ →
    ev K _ (binaryWittVariables p K r m) P ∈
      (Submodule.span K {wittFrobeniusSubstitution p (auxVarDepth r m) K (reducedExponentProduct K r) ^ initialVanishingOrder s l m} ⊔
          auxiliaryRelationSpace p K r m k (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M)) *
        weightAtMost p (auxVarDepth r m) K 1 (stageDegreeBound q r s l m κ : ℝ)

def LeadPowerDecomposition : Prop := RootConstraintClosedUnderWeightedComponents → BetaDiscountedApproximation → ReducedProductMembership → frobeniusRelationsMembership →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    wittFrobeniusSubstitution p _ K h ∈ rootAuxiliaryProductSpace p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (CoordinateFamily A : Fin n → CoordPolynomial K (auxVarDepth r m)),
      liftedVariable p K r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m *
            wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) -
          ∑ j, liftedVariable p K r m Constraint.beta ^ betaWeightDiscount r s l m * CoordinateFamily j * A j ∈
        auxiliaryRelationSpace p K r m k (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) *
          weightAtMost p (auxVarDepth r m) K 1 (2 * stageDegreeBound q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ weightAtMost p (auxVarDepth r m) K 1 κ ∧
          CoordinateFamily j ∈ weightAtMost p (auxVarDepth r m) K 1 (2 * stageDegreeBound q r s l m κ : ℝ) ∧
        (∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
          CoordinateFamily j ∈ weightAtMost p (auxVarDepth r m) K τ
            ((initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ - betaWeightDiscount r s l m * τ
                Constraint.beta)) ∧
        CoordinateFamily j ∈ (Submodule.span K {liftedVariable p K r m Constraint.lead ^ initialVanishingOrder s l m} ⊔
            auxiliaryRelationSpace p K r m k (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M)) *
          weightAtMost p (auxVarDepth r m) K 1 (4 * stageDegreeBound q r s l m κ : ℝ)

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.SquarefreeHomogeneousForm (rootAuxiliaryProductSpace initialNumeratorDegree numeratorPower annihilatingPolynomialDegreeBound stageWeightBound)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (RootConstraintClosedUnderWeightedComponents)

def stageSubmodule3 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : ResidueClosureWittVectors p) (θ : Fin n → ResidueClosureWittVectors p)
    (s₀ n₀ M : ResidueClosureWittVectors p)
    (τ : Constraint r → ℝ) : ℕ → Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)) :=
  wittNullSpace p (m + 1) k (auxiliaryPolynomialSystem r (numeratorPower q m) (splitBinaryForm g₀ θ) s₀ n₀ M) (stageVariable r)
      (stageOrder q s l m κ) τ
    (stageWeightBound 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r))

def BoundedMonomialDecomposition : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 →
      h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (Constraint r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X Constraint.denominatorVar ^ δ = aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h * Q₁ + X
          Constraint.denominatorVar ^ G * Q₂ +
        (X Constraint.bezoutFirst * X Constraint.denominatorVar + X Constraint.bezoutSecond * X Constraint.numeratorVar - C c) * Q₃

def MainMembershipStatement2 : Prop := RootConstraintClosedUnderWeightedComponents → BetaDiscountedApproximation → ReducedProductMembership → frobeniusRelationsMembership → LeadPowerDecomposition →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : ResidueClosureWittVectors p) (θ : Fin q → ResidueClosureWittVectors p) (s₀ n₀ M : ResidueClosureWittVectors p),
      IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) h ∈ rootAuxiliaryProductSpace p (PrimeCoordinates.PrimeFieldClosure p) m θ (r ^ 2) l
            (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
    wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar ^ initialNumeratorDegree q s l m * aeval
            ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) ∈
      (stageSubmodule3 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        auxiliaryRelationSpace p (PrimeCoordinates.PrimeFieldClosure p) r m k
            (splitGraphRelations p (PrimeCoordinates.PrimeFieldClosure p) r (numeratorPower q m) g₀ θ s₀ n₀ M)) *
      weightAtMost p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) 1 ((annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 : ℕ) : ℝ)

def NumeratorPowerMembership : Prop := frobeniusRelationsMembership → BoundedMonomialDecomposition →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : ResidueClosureWittVectors p) (θ : Fin q → ResidueClosureWittVectors p) (s₀ n₀ M : ResidueClosureWittVectors p),
      IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar ^ (initialNumeratorDegree q s l m + δ)) ∈
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p)
          (X Constraint.denominatorVar) ^ stageOrder q s l m κ 1} ⊔
        auxiliaryRelationSpace p (PrimeCoordinates.PrimeFieldClosure p) r m k
            (splitGraphRelations p (PrimeCoordinates.PrimeFieldClosure p) r (numeratorPower q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
          {wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p)
              (X Constraint.denominatorVar ^ initialNumeratorDegree q s l m * aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h)}) *
      weightAtMost p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) 1 ((annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 : ℕ) : ℝ)

def NumeratorPowerWeightBounds : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      (δ : ℕ), δ ≤ κ →
    ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
      wittFrobeniusSubstitution p (auxVarDepth r m) K (X Constraint.denominatorVar ^ (initialNumeratorDegree q s l m + δ)) ∈ weightAtMost p (auxVarDepth r m) K 1
              (annihilatingPolynomialDegreeBound 1 q r s l m κ : ℝ) ∧
      wittFrobeniusSubstitution p (auxVarDepth r m) K (X Constraint.denominatorVar ^ (initialNumeratorDegree q s l m + δ)) ∈
        weightAtMost p (auxVarDepth r m) K τ (stageWeightBound 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r) 1)

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.SquarefreeHomogeneousForm (initialNumeratorDegree numeratorPower annihilatingPolynomialDegreeBound stageVanishingOrder successorOrderBase depthScaledWeightBound stageWeightBound)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (RootConstraintClosedUnderWeightedComponents)

theorem second_stage_membership_of_inputs (hSat2 : RootConstraintClosedUnderWeightedComponents) (hSecondInput : BetaDiscountedApproximation) (hEvalEq13 : ReducedProductMembership) (hLiftAux22 : frobeniusRelationsMembership)
    (hAux10 : LeadPowerDecomposition) (hFirstStage4 : MainMembershipStatement2) (hBoundedMono : BoundedMonomialDecomposition) (hNumPowMem : NumeratorPowerMembership)
    (hNumWeight : NumeratorPowerWeightBounds) : FrobeniusPowerInWittNullSpace := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ (1 + 1) := by
    unfold stageVanishingOrder successorOrderBase; positivity
  have hSB : annihilatingPolynomialDegreeBound 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ
          (1 + 1)) := rfl
  have hSqLtP : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ stageVanishingOrder 1 q s l m κ (1 + 1) := by
      unfold stageVanishingOrder successorOrderBase
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s
        l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, hHPoly, hhom, hδ, hmem⟩ := hC p (PrimeCoordinates.PrimeFieldClosure p) θ (r ^ 2) hθ hSqLtP hκ
  refine ⟨initialNumeratorDegree q s l m + δ, ?_⟩
  have hHalfLe : 2 * (annihilatingPolynomialDegreeBound 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := hFirstStage4 hSat2 hSecondInput hEvalEq13 hLiftAux22 hAux10 q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs
      hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := hNumPowMem hLiftAux22 hBoundedMono q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ hHPoly hhom hδ
  obtain ⟨h2, h3⟩ := hNumWeight q s l m κ r hq hr p (PrimeCoordinates.PrimeFieldClosure p) δ hδ τ hτ
  have key := ArithmeticCore.A.mem_null_of_iterated_decompositions (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : Constraint r => m + 1) (PrimeCoordinates.PrimeFieldClosure p))
      (auxiliaryPolynomialSystem r (numeratorPower q m) (splitBinaryForm g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := stageWeightBound 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r))
    (U := fun j _ => wittFrobeniusSubstitution p _ _ (X (stageVariable r j)) ^ stageOrder q s l m κ j)
    (F := fun j => if j = 0 then
      wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p)
              (X Constraint.denominatorVar ^ initialNumeratorDegree q s l m * aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h)
      else wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar ^ (initialNumeratorDegree q s l m + δ)))
    (d := 1) le_rfl hHalfLe ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨ArithmeticCore.A.weight_at_most_mono10 (by exact_mod_cast hk) h2, h3⟩

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end
