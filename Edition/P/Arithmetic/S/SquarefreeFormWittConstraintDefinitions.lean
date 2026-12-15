/- Reading edition
Defines normalized valuation loss, stage weights, vanishing orders, and Witt polynomial
constraint spaces and formulates the existence condition for homogeneous auxiliary
polynomials.
-/

import P.Arithmetic.H.HeightEliminationFramework

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.HeightElimination IsDedekindDomain
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

section Target
variable {F : Type} [Field F] [NumberField F]

def evalBinaryForm {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a, b] G

def normalizedValuationLoss (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.intValuation (evalBinaryForm G a b) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

end Target

abbrev Constraint (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace Constraint
variable {r : ℕ}
abbrev denominatorVar : Constraint r := .inl 0
abbrev numeratorVar : Constraint r := .inl 1
abbrev beta : Constraint r := .inl 2
abbrev middleVar : Constraint r := .inl 3
abbrev bezoutFirst : Constraint r := .inl 7
abbrev bezoutSecond : Constraint r := .inl 8
end Constraint

def auxiliaryDegreeAllowance (s l m : ℕ) : ℕ := 2 * baseMultiplicity m * (l + s)
def initialVanishingOrder (s l m : ℕ) : ℕ := baseMultiplicity m * (l - (2 * s + 1))
def betaWeightDiscount (r s l m : ℕ) : ℕ := baseMultiplicity m * ((r - 1) * l - (s + 1) * r)
def depthScaledWeightBound (s l m : ℕ) : ℕ := (m + 1) * auxiliaryDegreeAllowance s l m
def numeratorPower (q m : ℕ) : ℕ := 4 * q * (m + 1)
def initialNumeratorDegree (q s l m : ℕ) : ℕ := numeratorPower q m * initialVanishingOrder s l m
def successorOrderBase (q s l m κ : ℕ) : ℕ := initialNumeratorDegree q s l m + κ + 1
def stageVanishingOrder (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => initialVanishingOrder s l m
  | j + 1 => (8 * d) ^ (j + 1) * successorOrderBase q s l m κ
def binaryWeightBound (q r : ℕ) (τ : Constraint r → ℝ) : ℝ :=
  max (τ Constraint.denominatorVar) (max (τ Constraint.numeratorVar) ((r * τ Constraint.beta + τ Constraint.middleVar) / q))
def stageWeightBound (d q r s l m κ : ℕ) (τ : Constraint r → ℝ) : ℕ → ℝ
  | 0 => d * ((initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ - betaWeightDiscount r s l m * τ Constraint.beta)
  | j + 1 => (d * (initialNumeratorDegree q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1),
               (stageVanishingOrder d q s l m κ (i + 1) : ℝ)) *
      binaryWeightBound q r τ
def annihilatingPolynomialDegreeBound (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ (d + 1))

section WittSection2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def wittShear (θ : WittVector p K) (e : ℕ) : CoordinateFamily p (Fin 2) (CoordPolynomial K (constantDepth 3 (m + 1))) :=
  ![wittVariables p (constantDepth 3 (m + 1)) K 0,
    WittVector.map (C : K →+* CoordPolynomial K (constantDepth 3 (m + 1))) θ * wittVariables p (constantDepth 3 (m + 1)) K 0 +
      wittVariables p (constantDepth 3 (m + 1)) K 1 ^ e * wittVariables p (constantDepth 3 (m + 1)) K 2]

def movingDerivativeSupportSpace (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  ⨅ I : WittMultiIndex (constantDepth 2 (m + 1)), (supportLowerBound p K m (g - (e + m + 1) * indexWeight p 1 I)).comap
    ((ev K _ (wittShear p K m θ e)).toLinearMap ∘ₗ D p K I)

def rootConstraintSpace {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) :
    Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  weightAtMost p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r),
        movingDerivativeSupportSpace p K m (θ v) e (T * ((e - 1) * l - s * e))

def rootAuxiliaryProductSpace {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) :
    Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ rootConstraintSpace p K m θ r l T s, ∃ A ∈ weightAtMost p _ K 1 δ, x = P * A}

end WittSection2

def rootAuxiliaryPolynomialExists (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p]
      (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      wittFrobeniusSubstitution p _ K h ∈ rootAuxiliaryProductSpace p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def auxiliaryPolynomialFamilyExists (q s : ℕ) (nf kf : ℕ → ℕ) : Prop := ∀ l, rootAuxiliaryPolynomialExists q s l (nf l) (kf l)

end ArithmeticCore.SquarefreeHomogeneousForm
