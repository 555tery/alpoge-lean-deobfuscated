/- Reading edition
Defines integral presentation data, prime selection and Witt determinant criteria,
auxiliary polynomial relations, and arithmetic reductions toward small homogeneous
relations and degree-one period bounds.
-/

import P.Vojta.I.IndependentSectionsFromPeriodBounds
import P.NumberFields.P.PeriodHeightReductionCriteria

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.SplitGadget HeightElimination
open StatementData (ht)
open ArithmeticCore.V.QuotientClosure (specialize IsLiftData WeightedCopyFamily hasSmallHomogeneousRelation)

structure IntegralPresentationData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  transferCost : logDegreeDiscScale B F ≤ ρ * J
  small : ∀ g, logHouse (c g) ≤ ρ * J
  size : ∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k
  hDenom6 : evaluationHom2 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, evaluationHom2 c (z ∘ .inl) den * z (.inr l) = evaluationHom2 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ logNorm2 M ≤ k * J

def RescaledPrimeSelectionBound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), logDegreeDiscScale B F ≤ ρ * J → (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHouse ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) → M ≠ 0 → logNorm2 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* ResidueClosureWittVectors p), IsUnit (σ M) ∧ k < p ∧
      vanishesOnWittNullSpace p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def AuxiliaryParameterEstimates : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPresentationData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm2 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k < p → IsUnit (s M) →
      denominatorFrobeniusPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      IsLiftData p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def HasSmallRelation3 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPresentationData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ logNorm2 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k < p → IsUnit (s M) →
      WeightedCopyFamily p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def largeNormTranslate : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 → 2 * fieldConstant2 F ≤ X →
  ∃ a : 𝓞 F, logHouse a ≤ X + 1 ∧ X - 1 ≤ logNorm2 (1 + a * g)

def differentDenominatorBound : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ logHouse δ ≤ 3 * fieldConstant2 F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

def IntegerBoxStatement : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, logHouse (y i) ≤ Y) →
    L + Y + C * fieldConstant2 F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * fieldConstant2 F ∧
      logHouse (t b) ≤ 2 * Real.log w ∧ logHouse (v b i) ≤ 2 * Real.log w

abbrev AuxiliaryRelationVar (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def clearedSubstitution {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (AuxiliaryRelationVar α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl _) => X (.inr (.inl 1)) - (1 + X (.inr (.inl 0)) * rename (.inl ∘ .inl) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 2)) * X (.inr (.inr (.inr (b, i, false)))))

def auxSlotVar {α β μ : Type} (u : α) : ℕ → AuxiliaryRelationVar α β μ
  | 0 => .inr (.inl 1)
  | 1 => .inl (.inl u)
  | _ => .inr (.inl 2)

def auxSlotWeight (a G : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | _ => G

def wittDeterminantVanishingCriterion : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (ResidueClosureWittVectors p)) (num : β → MvPolynomial α (ResidueClosureWittVectors p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : AuxiliaryRelationVar α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → IsLiftData p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + G) * s ≤ γ 2 → ∀ x : AuxiliaryRelationVar α β μ → ResidueClosureWittVectors p,
      vanishesOnWittNullSpace p n 3 k' x (clearedSubstitution den num e E mon) (auxSlotVar u) (auxSlotWeight a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def AuxiliaryBounds4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F) (ν : ℝ),
  ∑ i, ht (z i) + 2 * fieldConstant2 F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ logHouse (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ logHouse (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * fieldConstant2 F)

def dominatingIntegralCombination : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, logHouse (y f) ≤ (Fintype.card φ + 2) * fieldConstant2 F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')

def integralChartClearing : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ logHouse M ≤ 4 * fieldConstant2 F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), logHouse a ≤ ∑ f, ht (x f) + (Fintype.card φ + 5) * fieldConstant2 F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def LatticeConvolution : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), fieldConstant2 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHouse (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ logHouse (w f s i) ≤ ν) ∧
      (∀ f, logHouse (y f) ≤ ν' ∧ logHouse (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ logHouse U ≤ N * J ∧ M ≠ 0 ∧
      logHouse M ≤ N * fieldConstant2 F ∧ logHouse μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + negativeLocalLogSum β a b / finrank ℚ F ≤ logNorm2 U + N * fieldConstant2 F

def rescaledPrimeSelectionReduction : Prop := heightScaleProperties → (∃ B, nonzeroVanishingBound B) → RescaledPrimeSelectionBound
def largeNormTranslateOfApprox : Prop := fractionalIdealApproximation → largeNormTranslate
def differentDenominatorOfPlacement : Prop := fractionalIdealPlaceBounds → differentDenominatorBound
def scaledBasisOfDifferentDenominator : Prop := differentDenominatorBound → boundedIntegralRemainder → IntegerBoxStatement
def wittDeterminantVanishingReduction : Prop := QuantitativeInputs → wittDeterminantVanishingCriterion
def auxiliaryParameterReduction : Prop := heightScaleProperties → QuotientClosure.HouseBoundsStatement → QuotientClosure.specializationSizeBounds → RescaledPrimeSelectionBound → wittDeterminantVanishingCriterion →
  largeNormTranslate → IntegerBoxStatement → AuxiliaryParameterEstimates
def integerVanishingFromWittInputs : Prop := heightScaleProperties → QuotientClosure.weightedCopyAmplification → QuotientClosure.specializationSizeBounds → AuxiliaryParameterEstimates → HasSmallRelation3
def scaledPairOfPlacement : Prop := fractionalIdealPlaceBounds → AuxiliaryBounds4
def dominatingCombinationOfApprox : Prop := fractionalIdealApproximation → dominatingIntegralCombination
def chartClearingOfBounds : Prop := fractionalIdealApproximation → fractionalIdealPlaceBounds → integralChartClearing
def latticeConvolutionReduction : Prop := AuxiliaryBounds4 → dominatingIntegralCombination → integralChartClearing → LatticeConvolution
def linearPeriodBoundReduction : Prop := heightScaleProperties → QuotientClosure.HouseBoundsStatement → HasSmallRelation3 → LatticeConvolution → QuotientClosure.linearPeriodEncodingExists →
  QuotientClosure.periodWeightedCopyConstruction → IntegralScalingEstimates → RepresentationRelationsHold (· = 1)

end ArithmeticCore.NumberFields.Constants2
