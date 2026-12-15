/- Reading edition
Formulates single-placement, polynomial evaluation, tuple valuation and Witt reduction
compatibility conditions for rule systems built from number field data.
-/

import P.NumberFields.T.TruncatedConstraintAndVertexDataPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
open HeightElimination

def UnitRulesHaveAtMostOnePlacement : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : RuleParameters ι Unit s k),
  hasAtMostOnePlacement (ruleSystem ι κ Unit n s k x)

def LogHouseEvalBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → hasDegreeAndHeightBound k Q J ρ →
  logHouse (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def RuleCoordinateAdmissibility : Prop := LogHouseEvalBound → ConstantTupleScaleBounds →
    ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : RuleParameters ι Unit s k),
    (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm2 (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) * (logHouse (y l) - e l * Real.log q) ≤ J) →
    (∀ i, hasDegreeAndHeightBound k ((Q + 1) * importedConstantSizeC k) J (ρ i)) → (∀ j < s, y (pl j) = w j) →
        ApproximatesRuleData x (fun j _ => g j) τ γ →
    AdmissibleRuleCoordinates (ruleSystem ι κ Unit n s k x) Q J q M (integralInputTuple (s := s) (k := k) n y ρ pl)
      (inputDenominatorExp (s := s) (k := k) n e pl)

def ScaledLiftCompatibility : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* ResidueClosureWittVectors p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → ResidueClosureWittVectors p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : ResidueClosureWittVectors p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : ResidueClosureWittVectors p) ^ inputDenominatorExp (s := s) (k := k) n e pl v l *
      vertexWittFamily (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)))^[n - coordinateDepth ι κ Unit n s l]
        (σ (integralInputTuple (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end ArithmeticCore.NumberFields.PrimeSelectionBound
