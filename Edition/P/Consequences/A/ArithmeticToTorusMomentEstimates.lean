/- Reading edition
Packages arithmetic, lattice and Fourier estimates and combines them to derive weighted
additive energy bounds, Fourier moment bounds and moment estimates for periodic Laplace
eigenfunctions.
-/

module
public import P.Consequences.W.WeightedZeroSumEstimateDependencies
public import P.Vojta.T.ThreeExceptionalHeightInequalities

@[expose] public section

noncomputable section
namespace ArithmeticResults.TorusEigenfunctions
open Finset NumberField IsDedekindDomain Height Module MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

def ExceptionalOrLocalPairBound (G : ℕ → ℕ) : Prop := ∀ (g k : ℕ) (f : MvPolynomial (Fin 2) ℤ), 3 * k + 2 ≤ g → Bounded2 g f →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g → ∀ (s a : K) (t : Fin k → K), aeval ![s, a] f = 0 →
    aeval ![s, a] (pderiv 1 f) ≠ 0 → s ≠ 0 → a ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) →
      (Exceptional2 (G g) fun o : Option (Fin k) => o.elim s t) ∨
        LocalPairSumBound s a t (pairHeightBudget s a t / (g + 1) + Real.log |(discr K : ℝ)| + G g)

def ExtendedGridPoint (G : ℕ → ℕ) : Prop := ∀ (e k : ℕ) (K : Type) [Field K] [CharZero K] (U : Finset K), k + 1 ≤ e → G e ≤ #U →
  (∃ s ∈ U, ∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ Exceptional2 e fun o : Option (Fin k) => o.elim s t) ∧
  ∀ a : K, (∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ Exceptional2 e fun o : Option (Fin k) => o.elim a t) ∨
    ∃ f : MvPolynomial (Fin 2) ℤ, Bounded2 (G e) f ∧ ∀ s : K, aeval ![s, a] f = 0 ∧ aeval ![s, a] (pderiv 1 f) ≠ 0

def BoundedPolynomialCount (G : ℕ → ℕ) : Prop := ∀ (e : ℕ) (σ : Type) [Fintype σ], Fintype.card σ ≤ e →
  ∃ T : Finset (MvPolynomial σ ℤ), #T ≤ G e ∧ ∀ f, Bounded2 e f → f ∈ T

def DegreeEstimates : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ x : K, x ≠ 0 → ∃ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p, p ∈ Q ↔ p.valuation K x ≠ 1) ∧
    ∑ p ∈ Q, logNorm2 p ≤ 2 * logHeight₁ x) ∧
  ∀ (unitPairEndomorphism : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))), ∀ u ∈ (numberFieldValuationData unitPairEndomorphism Q).Γ,
    logHeight₁ u ≤ (numberFieldValuationData unitPairEndomorphism Q).size u

def QuadraticDiscriminantBound : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ u : K,
  (∀ v : InfinitePlace K, v u = 1) → (∀ q : ℚ, u ≠ q) → Real.log |(discr K : ℝ)| ≤ 2 * logHeight₁ u + 2

def QuadraticUnitCircleCount (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (H : ℕ) (U : Finset K),
  (∀ u ∈ U, (∀ v : InfinitePlace K, v u = 1) ∧ logHeight₁ u ≤ H) → #U ≤ G H

def LocalPairBoundTransfer : Prop := ∀ (K : Type) [Field K] [NumberField K] (unitPairEndomorphism : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K)))
  (S : Finset (numberFieldValuationData unitPairEndomorphism Q).P) (σ s : K) (k : ℕ) (u : Fin k → K) (E : ℝ), σ ≠ 0 → s ≠ 0 →
  (∀ j, u j ∈ (numberFieldValuationData unitPairEndomorphism Q).Γ) → LocalPairSumBound s (σ * unitPairEndomorphism σ) (fun j => u j / σ) E →
    ∑ j, (numberFieldValuationData unitPairEndomorphism Q).weightedPairScore S σ (u j) ≤
      E + ∑ p ∈ S, (numberFieldValuationData unitPairEndomorphism Q).w p + 2 * (logHeight₁ σ + logHeight₁ (unitPairEndomorphism σ) + logHeight₁ s)

def QuadraticSumHeightBounds : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (unitPairEndomorphism : K →+* K) (q : ℕ) (V : ℝ)
  (ι : Type) (τ : Finset ι) (z : ι → K) (σ : K), 1 ≤ q → 1 ≤ V → #τ ≤ q → σ = ∑ i ∈ τ, z i →
  (∀ i ∈ τ, z i * unitPairEndomorphism (z i) = 1 ∧ logHeight₁ (z i) ≤ 2 * V) → logHeight₁ σ ≤ 4 * q * V ∧
    logHeight₁ (unitPairEndomorphism σ) ≤ 4 * q * V ∧ logHeight₁ (σ * unitPairEndomorphism σ) ≤ 8 * q * V ∧ ∀ u : K, logHeight₁ u ≤ 2 * V →
      logHeight₁ (u / σ) ≤ 8 * q * V ∧ logHeight₁ (u / σ - 1) ≤ 8 * q * V ∧ logHeight₁ (u * unitPairEndomorphism σ - 1) ≤ 8 * q * V

def QuadraticValuationCount (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
  ∀ (unitPairEndomorphism : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) (q : ℕ), (numberFieldValuationData unitPairEndomorphism Q).UniformCountingBounds2 q (G q)

def OnRationalEllipse (S : Finset (ℤ × ℤ)) : Prop := ∃ A B C D E F : ℚ, B ^ 2 < 4 * A * C ∧
  ∀ ξ ∈ S, A * ξ.1 ^ 2 + B * ξ.1 * ξ.2 + C * ξ.2 ^ 2 + D * ξ.1 + E * ξ.2 + F = 0

def CircleToRationalEllipse : Prop := ∀ S, IsOnLatticeCircle S → OnRationalEllipse S

def QuadraticEllipseEmbedding : Prop := ∀ S, OnRationalEllipse S → ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
  ∃ (unitPairEndomorphism : K →+* K) (φ : ℤ × ℤ →+ K) (c : K), Function.Injective φ ∧
    ∀ ξ ∈ S, (φ ξ - c) * unitPairEndomorphism (φ ξ - c) = 1 ∧ ∀ v : InfinitePlace K, v (φ ξ - c) = 1

def WeightedEnergyBoundOfCoordinateBounds : Prop := ∀ (K : Type) [AddCommGroup K] (φ : ℤ × ℤ →+ K) (c : K) (S : Finset (ℤ × ℤ)) (A : Finset K)
  (l : ℕ) (L : ℝ), Function.Injective φ → (∀ ξ ∈ S, φ ξ - c ∈ A ∧ -(φ ξ - c) ∈ A) → UniformCoordinateBounds (2 * l) A L →
  ∀ b : ℤ × ℤ → ℝ, (∀ ξ, 0 ≤ b ξ) → weightedAdditiveEnergy l S b ≤ L * (∑ ξ ∈ S, b ξ ^ 2) ^ l

def FourierMomentExpansion : Prop := ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ), torusMoment 2 (expSum S a) = ∑ ξ ∈ S, ‖a ξ‖ ^ 2 ∧
  ∀ l : ℕ, torusMoment (2 * l) (expSum S a) ≤ weightedAdditiveEnergy l S fun ξ => ‖a ξ‖

def FiniteFourierReconstruction : Prop := ∀ (f : ℝ → ℝ → ℂ) (S : Finset (ℤ × ℤ)), Continuous (Function.uncurry f) →
  (∀ x y, f (x + 1) y = f x y ∧ f x (y + 1) = f x y) → (∀ ξ ∉ S, fourierCoeff f ξ = 0) →
    f = expSum S (fourierCoeff f)

def PeriodicDerivativeIntegralZero : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ F : ℂ → ℂ, ContDiff ℝ 1 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → ∀ v : ℂ,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ F (x * ω₁ + y * ω₂) v = 0

open Laplacian in
def EigenfunctionCircleSupport : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
    ∃ S, IsOnLatticeCircle S ∧ ∀ ξ ∉ S, fourierCoeff (fun x y => F (x * ω₁ + y * ω₂)) ξ = 0

def LocalPairBoundFromFrames : Prop := PolynomialBoundProperties → ∀ G, DegreeBoundStatement G G → ExceptionalOrLocalPairBound G
def PolynomialCountFromGrowth : Prop := GrowthClosureProperties → ∀ G, Good G → BoundedPolynomialCount G^[5]
def GridPointFromPolynomialCount : Prop := GrowthClosureProperties → PolynomialBoundProperties → ∀ G, Good G → BoundedPolynomialCount G^[5] → ExtendedGridPoint G^[9]
def QuadraticCountFromGrowth : Prop := GrowthClosureProperties → ∀ G, Good G → QuadraticUnitCircleCount G^[9]
def PairTransferFromDegreeEstimates : Prop := DegreeEstimates → LocalPairBoundTransfer
def QuadraticCountFromPairBounds : Prop := GrowthClosureProperties → PolynomialBoundProperties → DegreeEstimates → QuadraticDiscriminantBound → LocalPairBoundTransfer → QuadraticSumHeightBounds →
  ∀ G, Good G → ExceptionalOrLocalPairBound G → ExtendedGridPoint G^[9] → QuadraticUnitCircleCount G^[9] → QuadraticValuationCount G^[50]
def EnergyFromQuadraticCount : Prop := GrowthClosureProperties → DegreeEstimates → CircleToRationalEllipse → QuadraticEllipseEmbedding → WeightedEnergyBoundOfCoordinateBounds → UniformCoordinateBoundsOfValuationBounds →
  ∀ G, Good G → QuadraticValuationCount G^[50] → HasEnergyBound G^[90]
def FourierMomentsFromEnergy : Prop := FourierMomentExpansion → ∀ K K' : ℕ → ℕ, (∀ l, K l < K' l) → HasEnergyBound K → HasExpSumMomentBound K'
def CircleSupportFromDerivativeIntegral : Prop := PeriodicDerivativeIntegralZero → EigenfunctionCircleSupport
def EigenfunctionMomentsFromFourier : Prop := FourierMomentExpansion → FiniteFourierReconstruction → EigenfunctionCircleSupport → ∀ K, HasExpSumMomentBound K → HasEigenfunctionMomentBound K

structure CoreInputs : Prop where
  weightNormalization : WeightNormalizationAndRestriction
  rootData4 : PairBoundAndMinimum
  square : FiberSquareSumBound
  lowerData : SubsumBoundFromFiberSquares
  norm_proj_sq_le : WeightedCutAveraging
  periodData2 : QuarterBoundFromCutAveraging
  cover : PeriodRepresentation
  nonneg_of_cut_nonneg_min_transitive : ValuationCutRepresentation
  hSumEq6 : ZeroSumValuationExtrema
  valuation3 : LargeCoordinatesFromExtrema
  gapPair : ValuationGapPairWitness
  sparseGap : SparseGapFromExtrema
  support_dichotomy_from_gap_bounds : SupportDichotomyFromGapBounds
  fiberData3 : TripleBoundFromRestriction
  scoreBound : ScoreBoundFromSubsumFibers
  rangeBound2 : RangeBoundFromDichotomy
  relativeBound : RelativeBoundFromRanges
  translatedBound : TranslatedBoundFromRelativeBound
  DegreeEstimates3 : ExplicitParameterEstimates
  countData : ImprovementFromCutEstimates
  main_theorem5 : UniformBoundFromImprovement
  local_pair_bound_from_frames : LocalPairBoundFromFrames
  polyCount : PolynomialCountFromGrowth
  gridPoint3 : GridPointFromPolynomialCount
  hA8 : DegreeEstimates
  growth7 : QuadraticDiscriminantBound
  quadCount : QuadraticCountFromGrowth
  pairTransfer : PairTransferFromDegreeEstimates
  heightBounds : QuadraticSumHeightBounds
  pairCount2 : QuadraticCountFromPairBounds
  circleEllipse : CircleToRationalEllipse
  embed : QuadraticEllipseEmbedding
  transfer : WeightedEnergyBoundOfCoordinateBounds
  transfer12 : EnergyFromQuadraticCount
  hCount3 : FourierMomentExpansion
  fourier2 : FourierMomentsFromEnergy
  fourierRecon : FiniteFourierReconstruction
  derivIntegralZero : PeriodicDerivativeIntegralZero
  circleSupport : CircleSupportFromDerivativeIntegral
  eigenMoments : EigenfunctionMomentsFromFourier

theorem CoreInputs.uniform_coordinate_bounds_of_estimates (s : CoreInputs) : UniformCoordinateBoundsOfValuationBounds :=
  have d := s.lowerData s.square
  s.main_theorem5 s.rootData4 (s.countData s.weightNormalization d (s.periodData2 s.norm_proj_sq_le) s.cover s.nonneg_of_cut_nonneg_min_transitive s.DegreeEstimates3
    (s.translatedBound (s.relativeBound s.weightNormalization d (s.rangeBound2 (s.support_dichotomy_from_gap_bounds s.gapPair (s.sparseGap s.hSumEq6))
      (s.fiberData3 s.weightNormalization) (s.scoreBound s.weightNormalization d (s.valuation3 s.hSumEq6))))))

theorem CoreInputs.effective_height_results (s : CoreInputs) (additionLawsExistIff : GrowthClosureProperties) (sizes : PolynomialBoundProperties) {G : ℕ → ℕ} (h : Good G)
    (frames : DegreeBoundStatement G G) :
    HasEnergyBound (jump2 G) ∧ HasExpSumMomentBound (jump2 G) ∧ HasEigenfunctionMomentBound (jump2 G) := by
  have weightedAdditiveEnergy := s.transfer12 additionLawsExistIff s.hA8 s.circleEllipse s.embed s.transfer s.uniform_coordinate_bounds_of_estimates G h
    (s.pairCount2 additionLawsExistIff sizes s.hA8 s.growth7 (s.pairTransfer s.hA8) s.heightBounds G h
      (s.local_pair_bound_from_frames sizes G frames) (s.gridPoint3 additionLawsExistIff sizes G h (s.polyCount additionLawsExistIff G h))
      (s.quadCount additionLawsExistIff G h))
  obtain ⟨lt, -, -, mono, -, -, -, -, le, -⟩ := additionLawsExistIff G h
  have hlt : ∀ l, G^[90] l < jump2 G l := fun l =>
    calc G^[90] l < G^[91] l := by rw [Function.iterate_succ_apply' G 90]; exact lt _
      _ ≤ G^[99 ^ 1] l := mono _ _ _ _ (by norm_num) le_rfl
      _ ≤ jump2 G l := le 1 (by norm_num) l
  have moment := s.fourier2 s.hCount3 _ _ hlt weightedAdditiveEnergy
  refine ⟨fun l S hS b hb => (weightedAdditiveEnergy l S hS b hb).trans ?_, moment,
    s.eigenMoments s.hCount3 s.fourierRecon (s.circleSupport s.derivIntegralZero) _ moment⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hlt l).le) (by positivity)

end ArithmeticResults.TorusEigenfunctions
