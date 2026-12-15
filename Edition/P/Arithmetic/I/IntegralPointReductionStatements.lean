/- Reading edition
Defines the normalized sum of logarithmic prime norms and formulates model construction,
factorization, good reduction, and height estimates for S-integral points.
-/

import P.Arithmetic.I.IntegralModelsAndGoodReductionBounds
import P.Arithmetic.P.PlaneCurveModelsAndGenusZeroReductions
import P.Arithmetic.U.UniformWittVanishingStatement

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField Polynomial AuxiliaryTheory IsDedekindDomain Module
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open D (evalBivariate8)
open HeightElimination (logHouse)
open NumberFields (fieldConstant2 logNorm2 nonzeroWittVanishing)
open PlaneModel2 (AlgNumbers SaturatedFiltration value2)

def normalizedLogNormSum5 {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def ImportedModel : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  MonicRelationDegreeConditions a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
      evalBivariate8 G t s = 0 →
  ∃ (ParameterInputIndex : (𝓞 F)[X][X]) (j : ℕ) (s' : F), RectangleRepresentation a N ParameterInputIndex ∧
      MonicRelationDegreeConditions a N 0 (up ParameterInputIndex) ∧
    Irreducible ((up ParameterInputIndex).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    Control ParameterInputIndex (base_proof a N 1 ^ 3 * (coefficientHeightSum2 G + Real.log (l + 1) + fieldConstant2 F)) ∧
    evalBivariate8 (up ParameterInputIndex) (t + j) s' = 0 ∧ j ≤ finrank ℚ F ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def Construction3 : Prop := ∀ (m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  fieldConstant2 F + normalizedLogNormSum5 S ≤ Y →
  ∃ x w u1 hTransBound m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + hTransBound * w ∧
    logHouse x ≤ StatementData.ht t + 10 * m * Y ∧ m * logHouse w ≤ StatementData.ht t + 10 * m * Y ∧
        logHouse u1 ≤ StatementData.ht t + 10 * m * Y ∧
    logHouse hTransBound ≤ StatementData.ht t + 10 * m * Y ∧ logHouse m0 ≤ 10 * m * Y ∧ StatementData.ht t - 1 ≤ logNorm2 x

def commonDivisorGapReduction : Prop := ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, logHouse (A.coeff j) ≤ L) → (∀ j, logHouse (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ logHouse E ≤ 50 * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def absoluteIrreducibilityReduction : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (ParameterInputIndex :
    (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → RectangleRepresentation a N ParameterInputIndex → Control ParameterInputIndex Λ →
  Irreducible ((up ParameterInputIndex).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ logHouse E ≤ base_proof a N 1 ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* PrimeFieldClosure p),
    φ E ≠ 0 → N < p → Irreducible (ParameterInputIndex.map (mapRingHom φ))

def WittGrowthOutsideExceptionalPrimes : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F]
    (ParameterInputIndex : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), RectangleRepresentation a N ParameterInputIndex →
      MonicRelationDegreeConditions a N l (up ParameterInputIndex) →
  Irreducible ((up ParameterInputIndex).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
      Control ParameterInputIndex Λ → Real.log (l + 1) ≤ Λ →
  logHouse m0 ≤ Λ → logHouse (z 0) ≤ L → 2 * N * logHouse (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (norm2 (up ParameterInputIndex) (derivative (up ParameterInputIndex))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (rho2 a N ParameterInputIndex m0 q) = 0) →
  ∃ M : 𝓞 F, M ≠ 0 ∧ logHouse M ≤ base_proof a N 1 ^ 12 * (1 + Λ) + base_proof a N 1 * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), IsUnit (σ M) → N < p →
      Good a N l p (ParameterInputIndex.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def SIntegralPointHeightBound : Prop := ∀ (a N l Q : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F) (T : ℝ), 0 ≤ T →
    (∀ J, T ≤ J → nonzeroWittVanishing F (Fin 5) (Fin 2) 2 1 (hCompat8 a N) Q J) → MonicRelationDegreeConditions a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → evalBivariate8 G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    StatementData.ht t ≤ base_proof a N 1 ^ 18 * (Q + 1) * (coefficientHeightSum2 G + Real.log (l + 1) +
        fieldConstant2 F + normalizedLogNormSum5 S) + T

def boundedShearedPlaneModel : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, StatementData.ht (G.coeff m) ≤ H) →
    IsPlaneFunctionFieldModel (MvPolynomial.map i G) x y →
    ∃ (M : PlaneModel2.ImportedModel K δ ((δ + 2) ^ 22 * (H + fieldConstant2 K))) (C : SaturatedFiltration Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧
      a₀ ≠ 0 ∧ logHouse a₀ ≤ (δ + 2) ^ 22 * (H + fieldConstant2 K) ∧ C.t = x - κ * y ∧
      M.ForGenericSequence i C (algebraMap AlgNumbers Ω (i a₀) * y) ∧ DegreeBound3 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → value2 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def sIntegralBoundFromModelEstimates : Prop := PlaneModel2.RamifiedPlaceUniformizerRepresentation →
    PlaneModel2.BoundedAdaptedGeneratorExists → PlaneModel2.BoundedIntegralGeneratorEquation → boundedShearedPlaneModel →
  ShiftedDerivativeNormDenominatorBound → DehomogenizedEquationBounds → SIntegralPointHeightBound → uniformWittVanishing → sourceSiegel

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
