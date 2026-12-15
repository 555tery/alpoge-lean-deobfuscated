/- Reading edition
Defines truncated inverse substitutions, weighted polynomial norms, and implications
connecting bounded presentations, evaluation ideals, Taylor lifting, and divisible trace
dual frames.
-/

import P.NumberFields.I.IntegralPresentationsAndPolynomialJets

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

def positiveDegreeIndicesBelow (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def weightedHouseSum {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def areTruncatedInverses {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, congrBelowDegree m (aeval Φ (aeval G η)) η ∧ congrBelowDegree m (aeval G (aeval Φ η)) η

def WeightedPresentationOfTaylorLifts : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k : ℕ) (s : Fin r →
    𝓞 F) (ℓ H T : ℝ), 0 < m → m ≤ k →
  (∀ x : 𝓞 F, HasConstantTaylorJet m x → ∃ P, congrBelowDegree m (taylorExpansion s P) (C x) ∧
      hasWeightedPolynomialBound ℓ k P (Real.exp T * house (x : F) + Real.exp H)) →
  Nonempty (WeightedPresentationData (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H T)
def divisibleTraceDualFrameExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (Δ : 𝓞 F) (G : ℝ), Δ ≠ 0 →
  16 * finrank ℚ F * idealApproximationConstant F * house (Δ : F) ≤ G → ∃ b, hasBoundedTraceDualFrame b G ∧ ∀ i, Δ ∣ b i
def shiftedPresentationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logApproximationScale F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * dual_core_variant F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    BoundedIntegralPresentationWithFrame s ℓ (2 * 10 ^ 6 * dual_core_variant F ^ 2 * (logApproximationScale F + Real.log (K + 1)))

def shiftedPresentationReduction : Prop := boundedPresentationStatement → boundedTraceFrameStatement →
    translatedPresentationExtension → shiftedPresentationStatement
def boundedKernelGeneratorsReduction : Prop := weightedPolynomialEstimates → weightedValueLiftStatement → boundedKernelGeneratorsStatement
def differentLinearLiftReduction : Prop := weightedPolynomialEstimates → weightedValueLiftStatement → differentLinearLiftStatement
def localKernelGeneratorsReduction : Prop := maximalIdealGeneratorsStatement → localKernelGeneratorsStatement
def taylorVanishingReduction : Prop := localKernelGeneratorsStatement → taylorVanishingImpliesKernelPower
def leadingJetLiftReduction : Prop := weightedPolynomialEstimates → weightedValueLiftStatement →
    boundedKernelGeneratorsStatement → differentLinearLiftStatement → taylorVanishingImpliesKernelPower →
    leadingJetLiftStatement
def approximateJetLiftReduction : Prop := weightedPolynomialEstimates → approximateJetLiftStatement
def exactJetLiftReduction : Prop := weightedPolynomialEstimates → leadingJetLiftStatement → approximateJetLiftStatement →
    exactJetLiftStatement
def weightedPresentationReduction : Prop := shiftedPresentationStatement → weightedPolynomialEstimates →
    exactJetLiftStatement → WeightedPresentationOfTaylorLifts → weightedPresentationStatement
def reductionWithScaledTaylorLifting : Prop := DifferentAnnihilatesDifferentials → TaylorLiftingOfLinearLifts →
    DifferentPowerGivesConstantJet
def reductionFromSharedHypothesis : Prop := DifferentAnnihilatesDifferentials → LocalPowerCriterionForZeroDifferential

end ArithmeticCore.NumberFields
