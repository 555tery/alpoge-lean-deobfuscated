/- Reading edition
States the torsion basis construction, multipoint Witt vanishing and residue-to-unit
adjustment estimates, including an explicit ceiling constant quadratic in the index sizes.
-/

import P.NumberFields.I.IntegralPresentationReductionCriteria

noncomputable section
namespace ArithmeticCore.ExtendedVars.Arithmetic7
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.SplitGadget HeightElimination ArithmeticCore.NumberFields
  ArithmeticCore.NumberFields.Constants2
open StatementData (ht)
open ArithmeticCore.V.QuotientClosure (IsLiftData)

def nonsingularModularLift : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ],
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, logHouse (y i) ≤ Y) →
    L + Y + 20 * (Fintype.card μ + 1) * fieldConstant2 F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + 20 * (Fintype.card μ + 1) * fieldConstant2 F ∧
      logHouse (t b) ≤ 2 * Real.log w ∧ logHouse (v b i) ≤ 2 * Real.log w

def WittDeterminantVanishing : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (ResidueClosureWittVectors p)) (num : β → MvPolynomial α (ResidueClosureWittVectors p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : AuxiliaryRelationVar α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → IsLiftData p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x : AuxiliaryRelationVar α β μ → ResidueClosureWittVectors p,
      vanishesOnWittNullSpace p n 3 k' x (clearedSubstitution den num e E mon) (auxSlotVar u) (auxSlotWeight a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def unitAdjustmentConstant (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ) : ℕ :=
  ⌈100 * (A + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)⌉₊

def MultipointApproximationBound : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ),
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), fieldConstant2 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHouse (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ logHouse (w f s i) ≤ ν) ∧
      (∀ f, logHouse (y f) ≤ ν' ∧ logHouse (g f) ≤ unitAdjustmentConstant ζ φ A C * J) ∧ ν ≤ unitAdjustmentConstant ζ φ A C * J ∧
      ν' ≤ unitAdjustmentConstant ζ φ A C * J ∧ U ≠ 0 ∧ logHouse U ≤ unitAdjustmentConstant ζ φ A C * J ∧ M ≠ 0 ∧
      logHouse M ≤ unitAdjustmentConstant ζ φ A C * fieldConstant2 F ∧ logHouse μ ≤ unitAdjustmentConstant ζ φ A C * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + negativeLocalLogSum β a b / finrank ℚ F ≤ logNorm2 U + unitAdjustmentConstant ζ φ A C * fieldConstant2 F

def IntegralApproximationOfRemainder : Prop := differentDenominatorBound → boundedIntegralRemainder → nonsingularModularLift
def productChainToMultipointVanishing : Prop := QuantitativeInputs → WittDeterminantVanishing
def residueToUnitAdjustment : Prop := AuxiliaryBounds4 → dominatingIntegralCombination → integralChartClearing → MultipointApproximationBound

end ArithmeticCore.ExtendedVars.Arithmetic7
