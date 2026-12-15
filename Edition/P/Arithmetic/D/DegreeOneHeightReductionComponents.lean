/- Reading edition
Defines the forward growth and presentation estimates and combines them through an
assembly hypothesis to reduce degree one height algebraicity to period independence.
-/

import P.Arithmetic.P.ProjectiveHeightEstimateAssembly
import P.Vojta.Q.QuotientHeightEstimates

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.SplitGadget HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open StatementData (ht)
open ArithmeticCore.V.QuotientClosure (specialize WeightedCopyFamily hasSmallHomogeneousRelation GridBoundary HasTranscendenceBound QuotientRepresentation)
open ArithmeticCore.V.Vojta (Bounded2 QuotientHeightBound)
open Fintype (card)

def degreeOneForwardGrowthBound : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), ForwardStep a G G' → ∀ s n k c N : ℕ, n ≤ a → k ≤ s → c ≤ s →
  N ≤ G (Vojta.TransferCertificate.DegreeOneTransferOfAuxiliaryBounds.univariateHeightBound G (s + a) + (s + a) + n * k) →
  G (G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) + 8 * (s + a + 1) ^ 2) +
    (c + 3 + (4 * N + 1) * s + 1) ≤ G' s

def degreeOneHeightFromPresentation : Prop := heightScaleProperties → IntegralScalingEstimates →
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e k' K B B' N : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ GridBoundary (σ ⊕ ν) φ) ℤ)
    (num : HasTranscendenceBound ζ φ → MvPolynomial (Option γ ⊕ GridBoundary (σ ⊕ ν) φ) ℤ) (δ C H r ρ ρ' : ℝ),
  QuotientRepresentation 𝒜 (n * k) e den cof num →
  (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, VanishesOnIdeal I c → HasWeightedPeriodRepresentation 𝒜 p n k e c) →
  (Nonempty φ → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) → HasWeightedPeriodRepresentation 𝒜 p n k e c →
    ∀ (τ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (GridBoundary.exists_shift_large_norm_denominator f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ K, WeightedCopyFamily p _ n (specialize c' den) (fun l => specialize c' (num l)) GridBoundary.coordinate8 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'') →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), fieldConstant2 F ≤ J → (∀ f i, ht (z f i) ≤ H * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ H * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n' : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (basePoint5 ν₁ : ℝ),
      (∀ f s, n' f s ≠ 0 ∧ logHouse (n' f s) ≤ basePoint5 ∧ ∀ i, (w f s i : F) = n' f s * z f i ∧ logHouse (w f s i) ≤ basePoint5) ∧
      (∀ f, logHouse (y f) ≤ ν₁ ∧ logHouse (g f) ≤ N * J) ∧ basePoint5 ≤ N * J ∧ ν₁ ≤ N * J ∧ U ≠ 0 ∧ logHouse U ≤ N * J ∧ M ≠ 0 ∧
      logHouse M ≤ N * fieldConstant2 F ∧ logHouse μ ≤ N * J ∧ ∑ f, (y f : F) * n' f true ^ (n * k) / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n' f true ^ (n * k) / β f =
        U * (∑ f, (g f : F) * n' f false ^ (n * k) / β f + μ * ∑ f, (y f : F) * n' f true ^ (n * k) / β f) ∧
      ν₁ + (n * k : ℕ) * basePoint5 + negativeLocalLogSum β a b / finrank ℚ F ≤ logNorm2 U + N * fieldConstant2 F) →
  (∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : Option γ → 𝓞 F) z τ M,
    IntegralPresentationData den num k' B ρ' J c z τ M → 0 ≤ γ' → (γ' + 1 / k') * J ≤ logNorm2 (z (.inl (.inr (.inr 0)))) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k' < p → IsUnit (s M) →
      WeightedCopyFamily p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) GridBoundary.coordinate8 (.inr (.inr 0))
        τ γ' e k') →
    hasSmallHomogeneousRelation e (r * J) fun i => z (.inl (GridBoundary.coordinate8 i))) →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F), 1 ≤ J →
    (∀ g, ht (c g) ≤ J) → (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J →
    (∀ f i, ht (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) ≤ H * J) ∧
      ∀ f, ht (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) ≤ H * J) →
  0 < B' → B ≤ B' → K ≤ k' → k + 1 ≤ k' → N ≤ k' → (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' → card γ + 2 ≤ k' → 2 ≤ k' * δ →
  0 < ρ → ρ ≤ 1 → (card γ + 2) * ρ ≤ ρ' → 4 * N * ρ ≤ δ →
  ExplicitInequalities2.PeriodSmallAuxPolynomialBound 𝒜 I e B' δ C r ρ

def assembleDegreeOneHeightReduction : Prop := degreeOneForwardGrowthBound → degreeOneHeightFromPresentation → DegreeOnePeriodReduction

theorem independence_to_degree_one_height2 (levels : degreeOneForwardGrowthBound) (conclusion : degreeOneHeightFromPresentation)
    (parts : assembleDegreeOneHeightReduction) : DegreeOnePeriodReduction :=
  parts levels conclusion

end ArithmeticCore.UniformExplicitBoundsForm
