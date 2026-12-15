/- Reading edition
Defines a degree and discriminant height scale and states the propositions for ideal
placement, unit adjustment, chart clearing and auxiliary input data used in effective
period bounds.
-/

import P.Vojta.T.TeichmullerClearingAndRootSummation
import P.Vojta.T.TowerWittPolynomialsAndSelectedLogs
import P.Vojta.P.PolynomialRelationTransfer
import P.Vojta.F.FiniteSupportLogProductFormula
import P.Vojta.C.ChartRepresentationsAndHypersurfaceModels
import P.NumberFields.C.CommonDenominatorHeightEstimates
import P.Vojta.W.WittChartAndQuotientFoundations

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open MvPolynomial NumberField Module Height ArithmeticCore.V HeightElimination
open StatementData (ht)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.V.AuxiliaryTower (FrameExponentData StageSizeCondition)
open ArithmeticCore.V.SmallHeight2 (Frames2 scale_transfer_props IsOpenLocusPoint FiberTranscendenceDegreeLt Dominates2)

def logDegreeDiscScale (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (1 + Real.log (finrank ℚ F)) ^ B + logRootDiscriminant F

def FinitePlaceIntegerSelection : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ logHouse u ≤
      3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * fieldConstant2 F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def archimedeanPlacementBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ),
    (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * fieldConstant2 F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def TransferCertificate : Prop := ∀ (X : DerivationFrame), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, logJacobianDet X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ,
        ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ,
          ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → logDegreeDiscScale B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β)))
            (fun β i => z.val (ξ β i)) a b →
        HasBoundedRelation e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : StatementData.Pair} (𝒰 : Frames2 P)
end Descent

def heightScaleProperties : Prop := ∀ (F : Type) [Field F] [NumberField F], logDegreeDiscScale 1 F = fieldConstant2 F ∧
  ∀ B : ℕ, 1 ≤ logDegreeDiscScale B F ∧ degreeDiscriminantBound2 B F = B * logDegreeDiscScale B F ∧ ∀ B', B ≤ B' → logDegreeDiscScale B F ≤
      logDegreeDiscScale B' F
def ramifiedUniformizerReduction : Prop := fractionalIdealApproximation → FinitePlaceIntegerSelection
def archimedeanBoundOfPlacement : Prop := fractionalIdealPlaceBounds → archimedeanPlacementBound

end ArithmeticCore.NumberFields.Constants2

end

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
open StatementData (ht)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize IsLiftData WeightedCopyFamily hasSmallHomogeneousRelation)

structure IntegralPresentationData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  transferCost : logDegreeDiscScale B F ≤ ρ * J
  small : ∀ g, logHouse (c g) ≤ ρ * J
  size : ∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k
  hDenNeZero2 : evalParamsVars c (z ∘ .inl) den ≠ 0
  rel : ∀ l, evalParamsVars c (z ∘ .inl) den * z (.inr l) = evalParamsVars c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ logNorm2 M ≤ k * J

def AuxiliaryParameterEstimates : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPresentationData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm2 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k < p → IsUnit (s M) →
      denominatorFrobeniusPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      IsLiftData p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def largeNormTranslate : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 →
    2 * fieldConstant2 F ≤ X →
  ∃ a : 𝓞 F, logHouse a ≤ X + 1 ∧ X - 1 ≤ logNorm2 (1 + a * g)

def differentDenominatorBound : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ logHouse δ ≤
    3 * fieldConstant2 F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

abbrev AuxiliaryRelationVar (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def clearedSubstitution {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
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

def AuxiliaryBounds4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F)
    (ν : ℝ),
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
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), logHouse a ≤ ∑ f,
        ht (x f) + (Fintype.card φ + 5) * fieldConstant2 F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def LatticeConvolution : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), fieldConstant2 F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHouse (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ logHouse (w f s i) ≤ ν) ∧
      (∀ f, logHouse (y f) ≤ ν' ∧ logHouse (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ logHouse U ≤
          N * J ∧ M ≠ 0 ∧
      logHouse M ≤ N * fieldConstant2 F ∧ logHouse μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + negLogPlaceSum β a b / finrank ℚ F ≤ logNorm2 U + N * fieldConstant2 F

def largeNormTranslateOfApprox : Prop := fractionalIdealApproximation → largeNormTranslate
def differentDenominatorOfPlacement : Prop := fractionalIdealPlaceBounds → differentDenominatorBound
def scaledPairOfPlacement : Prop := fractionalIdealPlaceBounds → AuxiliaryBounds4
def dominatingCombinationOfApprox : Prop := fractionalIdealApproximation → dominatingIntegralCombination
def chartClearingOfBounds : Prop := fractionalIdealApproximation → fractionalIdealPlaceBounds → integralChartClearing

end ArithmeticCore.NumberFields.Constants2

end
