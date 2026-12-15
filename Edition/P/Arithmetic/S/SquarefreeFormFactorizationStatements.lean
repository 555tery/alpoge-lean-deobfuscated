/- Reading edition
Defines the arithmetic hypotheses on factorization data and formulates statements about
constraint null membership, splitting over Witt vectors and existence of bounded
factorizations.
-/

module
public import P.Arithmetic.S.SquarefreeFormWittConstraints

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Gadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.HeightElimination

def nullMembershipStatement : Prop :=
  ∀ q s l m κ d r k : ℕ, rootAuxiliaryPolynomialExists q s l m κ → 1 ≤ d → 3 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → annihilatingPolynomialDegreeBound d q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ L : WittSplittingData p (PrimeCoordinates.PrimeFieldClosure p) d q, ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ e : Fin d → ℕ, wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i, X (Constraint.denominatorVar, i) ^ e i) ∈
        constraintNullSubmodule p (PrimeCoordinates.PrimeFieldClosure p) d r m k (L.differenceChartEquations r (numeratorPower q m)) τ (stageThreshold d q r s l m κ τ)
          (stageVanishingOrder d q s l m κ) (d + 1)


def dehomogenizeAtFirstOne {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R := aeval ![1, Polynomial.X] G

def WittFormSplitting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (evalBinaryForm G 0 1) →
    ∀ (resultant4 : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (u w : Polynomial (WittVector p (PrimeCoordinates.PrimeFieldClosure p))), IsUnit resultant4 →
      u * dehomogenizeAtFirstOne G + w * Polynomial.derivative (dehomogenizeAtFirstOne G) = Polynomial.C resultant4 →
      ∃ θ : Fin q → WittVector p (PrimeCoordinates.PrimeFieldClosure p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (evalBinaryForm G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

section Field
variable {F : Type} [Field F] [NumberField F]

structure FactorizationDataConditions (d q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (h o A N : ℝ)
    (z : Constraint r → 𝓞 F) : Prop where
  rel : ∀ i, eval z (constraintPolynomial (𝓞 F) r K' G s₀ n₀ M i) = 0
  baseData20 : G.IsHomogeneous q
  coeff : ∀ i, logHouse (G.coeff i) ≤ o
  additional_joint_input_proof : ∃ (resultant4 : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ = evalBinaryForm G 0 1 * resultant4 ∧
    u * dehomogenizeAtFirstOne G + w * Polynomial.derivative (dehomogenizeAtFirstOne G) = Polynomial.C resultant4
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ Δ ≠ 0 ∧ z Constraint.denominatorVar ≠ 0
  const : r * integerLogHeight s₀ ≤ o ∧ integerLogHeight n₀ ≤ o ∧ integerLogHeight M ≤ o ∧ logHouse Δ ≤ o
  small : 0 ≤ o ∧ o ≤ h
  point : logHouse (z Constraint.denominatorVar) ≤ h + o ∧ logHouse (z Constraint.numeratorVar) ≤ h + o
  norm_a : d * (h - o) ≤ integerLogHeight (Algebra.norm ℤ (z Constraint.denominatorVar))
  mean : 0 ≤ A ∧ A ≤ q * h + o
  beta : logHouse (z Constraint.beta) ≤ (q * h - A + o) / r
  core : logHouse (z Constraint.normalize_with_positions) ≤ A + o
  lead : d * (K' * (h - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤ integerLogHeight (Algebra.norm ℤ (z Constraint.lead))
  all : ∀ x, logHouse (z x) ≤ (2 * K' + 9 * d * q) * h

end Field

def IntegralTupleConstruction (cF : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d q r K' : ℕ), Module.finrank ℚ F = d → 3 ≤ q → 2 ≤ r →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, 0 ≤ B → (∀ i, logHouse (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → evalBinaryForm G a b ≠ 0 →
      cF d q r * (onePlusLogAbsDiscriminant F + B) ≤ StatementData.ht ((a : F) / b) →
      ∃ (h : ℝ) (G' : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (A : ℝ) (z : Constraint r → 𝓞 F),
        StatementData.ht ((a : F) / b) ≤ h ∧
        FactorizationDataConditions d q r K' G' s₀ n₀ M Δ h (cF d q r * (onePlusLogAbsDiscriminant F + B)) A (normalizedValuationLoss q G a b) z

end ArithmeticCore.Gadget
