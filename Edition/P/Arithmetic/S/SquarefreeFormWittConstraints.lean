/- Reading edition
Defines a normalized prime contribution and height bound for squarefree binary forms,
together with polynomial constraints, weighted Witt submodules and auxiliary polynomial
existence statements.
-/

module
public import P.Arithmetic.H.HeightConductorEliminationFramework

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Gadget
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

def squarefreeFormHeightBound (d q : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, (∀ i, logHouse (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → evalBinaryForm G a b ≠ 0 →
      A * (onePlusLogAbsDiscriminant F + B) ≤ StatementData.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * StatementData.ht ((a : F) / b) ≤ normalizedValuationLoss q G a b

abbrev Constraint (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace Constraint
variable {r : ℕ}
abbrev denominatorVar : Constraint r := .inl 0
abbrev numeratorVar : Constraint r := .inl 1
abbrev beta : Constraint r := .inl 2
abbrev normalize_with_positions : Constraint r := .inl 3
abbrev zeta : Constraint r := .inl 4
abbrev combined_hypotheses : Constraint r := .inl 5
abbrev lead : Constraint r := .inl 6
abbrev bezoutFirst : Constraint r := .inl 7
abbrev bezoutSecond : Constraint r := .inl 8
abbrev coordinateSubmodule (j : Fin (r ^ 2 + 1)) : Constraint r := .inr j
end Constraint

section Relations
variable (R : Type) [CommRing R] (r : ℕ)

def constraintForm (G : MvPolynomial (Fin 2) R) : MvPolynomial (Constraint r) R := aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] G

def weightedFactorProduct : MvPolynomial (Constraint r) R := ∏ j, X (Constraint.coordinateSubmodule j) ^ ex r j

def auxMonomialProduct : MvPolynomial (Constraint r) R := ∏ j, X (Constraint.coordinateSubmodule j) ^ (ex r j - 1)

def constraintPolynomial (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) : Fin 5 → MvPolynomial (Constraint r) R :=
  ![C s₀ ^ r * constraintForm R r G - X Constraint.beta ^ r * X Constraint.normalize_with_positions,
    C n₀ * constraintForm R r G - weightedFactorProduct R r * X Constraint.combined_hypotheses,
    X Constraint.zeta * X Constraint.beta - C s₀,
    X Constraint.lead - X Constraint.denominatorVar ^ K' * auxMonomialProduct R r,
    X Constraint.bezoutFirst * X Constraint.denominatorVar + X Constraint.bezoutSecond * X Constraint.numeratorVar - C M]

end Relations

def stageFactor (r : ℕ) : ℕ → Constraint r
  | 0 => Constraint.lead
  | _ + 1 => Constraint.denominatorVar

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
  max (τ Constraint.denominatorVar) (max (τ Constraint.numeratorVar) ((r * τ Constraint.beta + τ Constraint.normalize_with_positions) / q))
def stageThreshold (d q r s l m κ : ℕ) (τ : Constraint r → ℝ) : ℕ → ℝ
  | 0 => d * ((initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ - betaWeightDiscount r s l m * τ Constraint.beta)
  | j + 1 => (d * (initialNumeratorDegree q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), (stageVanishingOrder d q s l m κ (i + 1) : ℝ)) *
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

def rootConstraintSpace {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  weightAtMost p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), movingDerivativeSupportSpace p K m (θ v) e (T * ((e - 1) * l - s * e))

def rootAuxiliaryProductSpace {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ rootConstraintSpace p K m θ r l T s, ∃ A ∈ weightAtMost p _ K 1 δ, x = P * A}

end WittSection2

def rootAuxiliaryPolynomialExists (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      wittFrobeniusSubstitution p _ K h ∈ rootAuxiliaryProductSpace p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def auxiliaryPolynomialFamilyExists (q s : ℕ) (estimates_of_tangent_lift kf : ℕ → ℕ) : Prop := ∀ l, rootAuxiliaryPolynomialExists q s l (estimates_of_tangent_lift l) (kf l)

section AuxiliaryParameterEstimates
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

abbrev constraintDepth : Constraint r × Fin d → ℕ := fun _ => m + 1

def wittRelationFamily3 (ρ : Fin d → Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) :
    CoordinateFamily p (Fin 5 × Fin d) (CoordPolynomial K (constraintDepth d r m)) :=
  fun x => eval₂ (WittVector.map (C : K →+* CoordPolynomial K (constraintDepth d r m))) (fun y => wittVariables p (constraintDepth d r m) K (y, x.2)) (ρ x.2 x.1)

def constraintNullSubmodule (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) (τ : Constraint r → ℝ)
    (γ : ℕ → ℝ) (g : ℕ → ℕ) : ℕ → Submodule K (CoordPolynomial K (constraintDepth d r m)) :=
  null (κ := Fin 5 × Fin d) (φ := Unit) p K (m + 1) k (wittRelationFamily3 p K d r m ρ) (fun x => τ x.1) γ
    fun j _ => (∏ i, wittFrobeniusSubstitution p (constraintDepth d r m) K (X (stageFactor r j, i))) ^ g j

end AuxiliaryParameterEstimates

structure WittSplittingData (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q : ℕ) where
  lead : Fin d → WittVector p K
  root : Fin d → Fin q → WittVector p K
  coeffs3 : Fin d → Fin 3 → WittVector p K
  lead_isUnit : ∀ i, IsUnit (lead i)
  rootCoeffZeroInjective : ∀ i, Function.Injective fun v => (root i v).coeff 0
  coeff_isUnit : ∀ i c, IsUnit (coeffs3 i c)

def WittSplittingData.tripleForm {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : WittSplittingData p K d q) (i : Fin d) :
    MvPolynomial (Fin 2) (WittVector p K) :=
  C (L.lead i) * ∏ v, (X 1 - C (L.root i v) * X 0)

def WittSplittingData.differenceChartEquations {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : WittSplittingData p K d q) (r K' : ℕ)
    (i : Fin d) : Fin 5 → MvPolynomial (Constraint r) (WittVector p K) :=
  constraintPolynomial (WittVector p K) r K' (L.tripleForm i) (L.coeffs3 i 0) (L.coeffs3 i 1) (L.coeffs3 i 2)

end ArithmeticCore.Gadget
