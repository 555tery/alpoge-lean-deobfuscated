/- Reading edition
Formulates divisibility and weight conditions for moving derivatives, Taylor sums, root
cofactor identities, local root approximations and Frobenius lifts of graph relations.
-/

import P.NumberFields.A.AuxiliaryWittGraphDefinitionsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.Gadget (movingDerivativeSupportSpace)
open ArithmeticCore.Gadget.MonicPolynomialData (lowWeightTaylorSum frobeniusRootMatrix frobeniusWeight2)

def MovingDerivativeDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (I : WittMultiIndex (constantDepth 2 (m + 1))) (y : Constraint r) (L U : WittVector p (CoordPolynomial K (auxVarDepth r m)))
    (N : ℕ), P ∈ movingDerivativeSupportSpace p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * indexWeight p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (U.coeff j).vars) →
    ∃ R : CoordPolynomial K (auxVarDepth r m),
      ev K (constantDepth 2 (m + 1)) ![L, WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U] (D p K I P) =
        liftedVariable p K r m y ^ N * R

def WeightBoundAfterFactorRemoval : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r) (N : ℕ) (Q R : CoordPolynomial K (auxVarDepth r m))
    (ω : Constraint r → ℝ) (γ : ℝ), Q = liftedVariable p K r m y ^ N * R → Q ∈ weightAtMost p (auxVarDepth r m) K ω γ →
    R ∈ weightAtMost p (auxVarDepth r m) K ω (γ - N * ω y)

def DistinctPowerProductDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → Constraint r) (N : Fin n → ℕ)
    (Q : CoordPolynomial K (auxVarDepth r m)), Function.Injective y → (∀ j, ∃ R, Q = liftedVariable p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, liftedVariable p K r m (y j) ^ N j) * R

def LowWeightTaylorRemainderBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : CoordPolynomial K (constantDepth 2 (m + 1))) (x : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)))
    (w : WittVector p (CoordPolynomial K (auxVarDepth r m))) (D' Λ Γ : ℝ),
    P ∈ weightAtMost p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w]) P -
        lowWeightTaylorSum p K m P x ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] ∈
      relationSubmodule2 p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 ((Λ + Γ) * D')

def TruncatedRootCofactorIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (CoordPolynomial K (auxVarDepth r m))),
    WittVector.truncate (m + 1) (rootCofactor p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          wittVariables p (auxVarDepth r m) K Constraint.numeratorVar) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) +
          evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def TaylorStepMembership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (CoordPolynomial K (auxVarDepth r m))) (P : CoordPolynomial K (constantDepth 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (rootCofactor p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * evaluatedRelations p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (frobeniusWeight2 p (constantDepth 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        wittVariables p (auxVarDepth r m) K Constraint.denominatorVar).coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) + Y * w).coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m)) →
    (rootCofactor p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (wittVariablePair p K r m) P -
        ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          lowWeightTaylorSum p K m P
            ![WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                wittVariables p (auxVarDepth r m) K Constraint.denominatorVar,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) + Y * w]
            ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] ∈
      relationSubmodule2 p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def LowWeightTaylorDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (y : Constraint r) (L U : WittVector p (CoordPolynomial K (auxVarDepth r m)))
    (E' : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m))) (N : ℕ), P ∈ movingDerivativeSupportSpace p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (U.coeff j).vars) →
    ∃ R, lowWeightTaylorSum p K m P ![L, WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U] E' = liftedVariable p K r m y ^ N * R

def frobeniusRelationsMembership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    wittFrobeniusSubstitution p (auxVarDepth r m) K (map (frobeniusRootMatrix p K m) (ρ j)) ∈ relationSubmodule2 p K r m k ρ

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
