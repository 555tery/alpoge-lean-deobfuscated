/- Reading edition
Defines Witt vector null spaces and several vanishing statements for polynomial systems
over number field integers, then chains rule, scaled, balanced and nonzero reductions into
one uniform vanishing bound.
-/

import P.Arithmetic.V.VanishingThresholdsAndAbcReductions
import P.NumberFields.C.ConstantTaylorJetsAndDifferent
import P.NumberFields.U.UniformHeightAndBinaryFormRadicals

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

abbrev ResidueClosureWittVectors (p : ℕ) [Fact p.Prime] : Type := WittVector p (PrimeCoordinates.PrimeFieldClosure p)

def logNorm2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := integerLogHeight (Algebra.norm ℤ x) / Module.finrank ℚ F

def hasDegreeAndHeightBound {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ) (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * logHouse (ρ.coeff a) ≤ J

def wittNullSpace (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :=
  null (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k
    (fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)) τ γ
    fun j _ => wittFrobeniusSubstitution p _ _ (X (u j)) ^ g j

def vanishesOnWittNullSpace (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → ResidueClosureWittVectors p) (ρ : κ →
    MvPolynomial ι (ResidueClosureWittVectors p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ wittNullSpace p n k ρ u g τ γ s, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z G = 0

section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ)

def wittVanishingWith (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
    (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, hasDegreeAndHeightBound k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) →
    M ≠ 0 → logNorm2 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* ResidueClosureWittVectors p), IsUnit (σ M) ∧ k < p ∧
      vanishesOnWittNullSpace p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ

def nonzeroWittVanishing : Prop := wittVanishingWith F ι κ n s k Q J fun u => u ≠ 0

def balancedWittVanishing : Prop := wittVanishingWith F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖

def denominatorWittVanishing : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm2 (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (w j) / J)) →
    M ≠ 0 → logNorm2 M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (logHouse (y l) - e l * Real.log q) ≤ J) →
      (∀ i, hasDegreeAndHeightBound k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* ResidueClosureWittVectors p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → ResidueClosureWittVectors p, (∀ l, (q : ResidueClosureWittVectors p) ^ e l * z l = σ (y l)) →
          vanishesOnWittNullSpace p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus

def uniformVanishingBound (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (J : ℝ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k → parameterBound4 (B k) F ≤ J → P F ι κ n s k (B k) J

def nonzeroVanishingBound (B : ℕ → ℕ) : Prop := uniformVanishingBound (fun F _ _ ι κ _ _ => nonzeroWittVanishing F ι κ) B
def balancedVanishingBound (B : ℕ → ℕ) : Prop := uniformVanishingBound (fun F _ _ ι κ _ _ => balancedWittVanishing F ι κ) B
def scaledVanishingBound (B : ℕ → ℕ) : Prop := uniformVanishingBound (fun F _ _ ι κ _ _ => denominatorWittVanishing F ι κ) B

section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ResidueClosureWittVectors p)
def constraintAnnihilator : Constraint ι V → Submodule (PrimeCoordinates.PrimeFieldClosure p)
    (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N)
  | .t z T θ => truncatedAnnihilator p dep _ N (translatedWeightAbove dep _ (y z) (indicatorWeight2 T) (θ * N))
  | .c ω γ => truncatedAnnihilator p dep _ N (weightBelow p dep _ (fun l => (ω l : ℝ)) (γ * N))
def normalizedDimensionGain (x x' : LatticeExpression (Constraint ι V)) : ℝ :=
  dimensionGain (x.eval (constraintAnnihilator p dep N y)) (x'.eval (constraintAnnihilator p dep N y)) /
    Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N)
end Mirror

section Machine
variable {F : Type} [Field F] [NumberField F] (T : RuleSystem)

structure AdmissibleRuleCoordinates (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (logHouse (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  sum_product_of_injective_placement : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * logNorm2 (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J
  flat : taylorJetHeightBound T.n F ≤ J ∧ (∀ l, taylorJetHeightBound T.n F ≤ T.τ l * J) ∧ (∀ v l, HasConstantTaylorJet T.n (y v l)) ∧
    ∀ v ∈ T.small, ∀ l, ∃ c : ℤ, y v l = c

variable (F) in
def ruleApproximationStatement (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → logNorm2 M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleRuleCoordinates T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* ResidueClosureWittVectors p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y' : T.V → T.ι → ResidueClosureWittVectors p,
        (∀ v l, (q : ResidueClosureWittVectors p) ^ e v l * y' v l = (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.approximateRuleInequalities T (normalizedDimensionGain p T.dep N y') (fun v l => logNorm2 (y v l) / J) (1 / T.k)
end Machine

def hasAtMostOnePlacement (T : RuleSystem) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1

def UniformGradeExposure (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : RuleSystem) (J : ℝ), T.WellFormed → hasAtMostOnePlacement T → (∀ l, T.τ l ≤ 1) →
    parameterBound4 (B T.k) F ≤ J → ruleApproximationStatement F T (B T.k) J

def ruleToScaledVanishingReduction : Prop := ∀ B : ℕ → ℕ, UniformGradeExposure B → scaledVanishingBound (E.importedConstantC B)
def scaledToBalancedVanishingReduction : Prop := ∀ B : ℕ → ℕ, scaledVanishingBound B → balancedVanishingBound (E.constantH2 B)
end ArithmeticCore.NumberFields

namespace ArithmeticCore.NumberFields
def rescaledRuleBound (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)
def balancedToNonzeroVanishingReduction : Prop := ∀ B : ℕ → ℕ, balancedVanishingBound B → nonzeroVanishingBound (rescaledRuleBound B)

theorem nonzero_vanishing_bound_of_rule_bound {B : ℕ → ℕ} (hM : UniformGradeExposure B) (h₁ :
    ruleToScaledVanishingReduction) (h₂ : scaledToBalancedVanishingReduction) (h₃ : balancedToNonzeroVanishingReduction) :
    nonzeroVanishingBound (rescaledRuleBound (E.constantH2 (E.importedConstantC B))) := h₃ _ (h₂ _ (h₁ _ hM))
end ArithmeticCore.NumberFields
