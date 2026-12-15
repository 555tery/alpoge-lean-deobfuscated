/- Reading edition
Defines intermediate analytic and arithmetic statements and combines their implications
with explicit bounds to derive height, finiteness and logarithmic differential
conclusions.
-/

import P.Hypersurfaces.U.UniformFrameAndHeightAssembly
import P.Hypersurfaces.S.SpecializationAndGeometricOrbits
import P.Hyperbolicity.L.LogPluriformsAndArithmeticFiniteness
import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields

noncomputable section

open MvPolynomial Metric ArithmeticCore ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2

namespace SmoothHypersurfaces2

def AlgebraicOrIndependentLogForms : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → IsSmoothForm2 F → (∀ O : ValuationSubring K, Over k O → Log2.OffBoundary2 g e x O → PotentialGoodReduction O F) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios2 k p m (fun i => ImportedLogarithmicSpecialAck.power2 k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), Over k O → Log2.IsLogOn2 g e x O (ImportedLogarithmicSpecialAck.power2 k m τ (f i))

def weightedSimplex : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K) (f : K),
  (AlgebraicIndependent k τ → f ≠ 0 → IndependentRatios2 k p m fun i => ImportedLogarithmicSpecialAck.power2 k m τ (f * one2 τ i)) ∧
  ∀ (O : ValuationSubring K) (Z : Set K) (ρ : K), Over k O → Frame k O Z τ ρ → f * ρ ^ m ∈ O →
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧ (∀ a e i, z a e i ≠ 0 ∧ z a e i ∈ Z) ∧
      ImportedLogarithmicSpecialAck.power2 k m τ f =
        ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD2 k p (z a e) : PluriForm2 k K p m)

def BoundaryModelHeightBound : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∃ l, aeval x (ψ l) ≠ 0) →
  ∃ (Y : ImportedModel ℚ K) (Δ : ImportedLogarithmicSpecialAck.WeightedEquationSystem Y) (j : Fin Δ.count) (π : Fin (Y.M + 1) → MvPolynomial ι ℚ),
    π 0 = 1 ∧ (∀ b, Y.x b = aeval x (π b)) ∧ Δ.weight j = 0 ∧
    (∀ O : ValuationSubring K, Over ℚ O → ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) ∨
      ∃ w, Δ.IsLocalEquationValue O j w ∧ O.valuation w < 1) ∧
    (∀ (F : Type) [Field F] [CharZero F] (T : Finset F) (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.IsValuativelyIntegral T fun b => aeval y (π b)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (N : ℕ), 0 < N →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, O.valuation (N : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.exceptionalPlaceLogSum (fun b => aeval y (π b)) ≤ Module.finrank ℚ F * Real.log N

def AnalyticPeriodChartExistence : Prop := ∀ (k E ι : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Finite ι] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (ξ : Fin p → E) (u : ι → E),
  Nonempty (ImportedModel k E) → A.FG → IsTranscendenceBasis k (fun i => (τ i : E)) →
  (∀ i j, δ i (τ j) = if i = j then 1 else 0) → (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) →
  IsTranscendenceBasis k ξ →
  ∃ (t : E) (Δ : MvPolynomial (Fin p) k) (Z : PeriodRepresentation p) (R : Subalgebra k E) (h : A ≤ R) (ev : ComplexVec p × ℂ → R →ₐ[k] ℂ),
    IsPrimitiveElementRepresentation ξ t Δ Z ∧ (∀ i, u i ∈ R ∧ ∃ S : Polynomial (MvPolynomial (Fin p) k), evalPolynomialAtParams ξ t S = aeval ξ Δ * u i) ∧
    (∀ S : Polynomial (MvPolynomial (Fin p) k), ∃ hS : evalPolynomialAtParams ξ t S ∈ R,
      ∀ q ∈ Z.periodPoints2, ev q ⟨_, hS⟩ = evalAt4 (complexifyPolynomial S) q) ∧
    ∀ U σ, Z.IsLocalSection U σ → (∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U) ∧
      ∃ V : ComplexVec p → Matrix (Fin p) (Fin p) ℂ, ContinuousOn V U ∧ ∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ (a : A) j,
        fderiv ℂ (fun y' => ev (y', σ y') (Subalgebra.inclusion h a)) y (restrictToVar j) =
          ∑ i, V y j i * ev (y, σ y) (Subalgebra.inclusion h (δ i a))

def LogWeightLocalEstimates : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (ComplexVec p)) (Φ : ComplexVec p → A →ₐ[k] ℂ) (g : ComplexVec p → ℂ)
  (V : ComplexVec p → Matrix (Fin p) (Fin p) ℂ), 0 < p → StrictlyConvexWeight δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U → ContinuousOn V U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (restrictToVar j) = ∑ i, V y j i * Φ y (δ i a)) →
    IsExpBounded2 U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, isViscosityMongeAmpereBound (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

def IndependentSectionsOfPeriodBounds : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p M m j r : ℕ)
  (x : Fin M → E) (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : PeriodRepresentation p)
  (X : Fin M → Polynomial (MvPolynomial (Fin p) k)) (S : Fin r → Polynomial (MvPolynomial (Fin p) ℂ)),
  IsPrimitiveElementRepresentation ξ t Δ Z → (∀ b, evalPolynomialAtParams ξ t (X b) = aeval ξ Δ * x b) → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ q ∈ Z.periodPoints2,
    ‖evalAt4 (S i) q‖ ^ 2 * normSq2 (Z.ratio_const_of_sq_eq (fun b => complexifyPolynomial (X b)) 1 q) ^ m ≤ B * (1 + normSq2 q.1) ^ j) →
      ∃ w : Fin r → E, LinearIndependent k w ∧ ∀ a, CoordinateDomination k x ξ m j (w a)

def ImportedBelow : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (Y : ImportedModel k E)
  (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : PeriodRepresentation p)
  (X : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k)) (w : ComplexVec p × ℂ → ℝ) (B : ℝ), 0 < p →
  IsTranscendenceBasis k ξ → IsPrimitiveElementRepresentation ξ t Δ Z → X 0 = Polynomial.C Δ → (∀ b, evalPolynomialAtParams ξ t (X b) = aeval ξ Δ * Y.x b) →
  Z.hasLocalMongeAmpereBound w →
  (∀ q ∈ Z.periodPoints2, w q ≤ B + Real.log (1 + normSq2 q.1) - Real.log (normSq2 (Z.ratio_const_of_sq_eq (fun b => complexifyPolynomial (X b)) 1 q))) →
    ∃ (m : ℕ) (s : E), s ≠ 0 ∧ CoordinateDomination k Y.x ξ (m + 1) m s

def CommonModelForValuationBounds : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] [Nonempty J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A)
  (b : J → A), A.FG → (∀ j, b j ≠ 0 ∧ ∃ β, a j β ≠ 0) →
  ∃ (q : ℕ) (z : Fin (q + 1) → A) (Y : ImportedModel k E) (X : Fin (Y.M + 1) → A), z 0 ≠ 0 ∧
    IntermediateField.adjoin k (Set.range fun i => (z i : E) / z 0) = ⊤ ∧ (∀ i, Y.x i = (X i : E) / X 0) ∧
    (∀ W : (A →ₐ[k] ℂ) → ℝ, (∀ φ, 0 ≤ W φ) → (∀ j, ∃ B : ℝ, ∀ φ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
      ∃ B : ℝ, ∀ φ, W φ * ∑ i, ‖φ (X i)‖ ^ 2 ≤ B * ∑ i, ‖φ (z i)‖ ^ 2) ∧
    ∀ (O : ValuationSubring E) (m : ℕ) (s : E), (∀ i, ∃ i', O.valuation (s * (X i : E) ^ (m + 1)) ≤
      O.valuation (z i' : E) ^ m) → ∀ i j, ∃ β,
        O.valuation (s * (z 0 : E) * (one2 τ i : A) * (b j : E) ^ (m + 1)) ≤ O.valuation (a j β : E) ^ (m + 1)

structure ReductionImplications : Prop where
  first_component : ImportedLogarithmicSpecialAck.ValuationCoverCompactness → ValuationCompactness
  valuationResult : ImportedLogarithmicSpecialAck.AlgebraicLogDifferentialMemSpan → LogDerivativeExpansion
  preservingFields : Log2.ExistsModelForHomogeneousFamily → DerivationCriteria → FiniteLogDerivationChartCover
  reg : ImportedLogarithmicSpecialAck.WedgeIndependenceAndEvaluation → DerivationCriteria → weightedSimplex
  boundaryHeightBound : BoundaryModelHeightBound
  frameHeightBound : ImportedLogarithmicSpecialAck.ProjectiveHeightBound → weightedSimplex → BoundaryModelHeightBound → LogFrameSpecializationHeightBound
  right_terminal_step : RootMonodromy → holomorphicMeanValueAndMontel → ExistsPeriodRepresentationWithDenominator → BranchDerivativeCompatibility → DerivationCriteria → AnalyticPeriodChartExistence
  logWeightEstimates : leviFormCalculus → LogWeightLocalEstimates
  independence : DominationOfLinearCombinationBound → IndependentSectionsOfPeriodBounds
  below : independentPolynomialFamily → SectionExistenceAndDimensionBound → IndependentSectionsOfPeriodBounds → ImportedBelow
  uniform_bounds_of_system_bounds : CommonModelForValuationBounds
  companionInput : ExistsDominatingTranscendenceBasisRatios → EvaluationBoundOfDomination → AnalyticPeriodChartExistence → LogWeightLocalEstimates → ImportedBelow → CommonModelForValuationBounds → SimultaneousValuationBound
  quantitative_companion : UniformFrameExistence → weightedSimplex → AlgebraicOrIndependentLogForms
  frameSpecialization : ImportedLogarithmicSpecialAck.FiniteIntegralRatioImage → weightedSimplex → BoundaryModelHeightBound → ValuationFrameSpecialization

structure ArithBounds : Prop where
  compactness : ImportedLogarithmicSpecialAck.ValuationCoverCompactness
  uniformizer_step : ImportedLogarithmicSpecialAck.AlgebraicLogDifferentialMemSpan
  evaluation : ImportedLogarithmicSpecialAck.WedgeIndependenceAndEvaluation
  projective_height_bound : ImportedLogarithmicSpecialAck.ProjectiveHeightBound
  smoothModelMonomial : Log2.ExistsModelForHomogeneousFamily
  exists_local_sheets_of_covering : RootMonodromy
  pointwiseInput : holomorphicMeanValueAndMontel
  slopeOneCover : ExistsPeriodRepresentationWithDenominator
  right_terminal_condition : BranchDerivativeCompatibility
  base20 : leviFormCalculus
  penultimate_consequence : DominationOfLinearCombinationBound
  common_pointwise_consequence : EvaluationBoundOfDomination
  pointwise_conclusion : independentPolynomialFamily
  terminal_consequence : SectionExistenceAndDimensionBound
  noetherNormalization : ExistsDominatingTranscendenceBasisRatios
  finite_integral_ratio_image : ImportedLogarithmicSpecialAck.FiniteIntegralRatioImage

theorem main_results_of_explicit_bounds (hm : ExistsInvariantFormMetric) (l : FrameImplications) (g : SpecializationInputs) (x : ReductionImplications) (a : ArithBounds) :
    (SIntegralOrbitFiniteness ∧ SIntegralFormHeightBound ∧ IntegerFormCoefficientBound ∧ Szpiro2 ∧ EquivalentFormFiniteness) ∧ AlgebraicOrIndependentLogForms ∧ GeometricOrbitFiniteness :=
  have hReg := x.reg a.evaluation l.latticeInput
  have hRegData : ValuationLogChartInputs := ⟨x.first_component a.compactness, x.valuationResult a.uniformizer_step,
    x.frameHeightBound a.projective_height_bound hReg x.boundaryHeightBound, x.preservingFields a.smoothModelMonomial l.latticeInput,
    x.companionInput a.noetherNormalization a.common_pointwise_consequence
      (x.right_terminal_step a.exists_local_sheets_of_covering a.pointwiseInput a.slopeOneCover a.right_terminal_condition l.latticeInput) (x.logWeightEstimates a.base20)
      (x.below a.pointwise_conclusion a.terminal_consequence (x.independence a.penultimate_consequence)) x.uniform_bounds_of_system_bounds⟩
  ⟨cases_of_input_bound hm l hRegData, x.quantitative_companion (uniform_frame_exists hm l hRegData) hReg,
    geometric_finiteness_of_specialization g l.elimination2 l.substitutionLaws (l.goodReduction2 l.substitutionLaws) (uniform_frame_exists hm l hRegData)
      (x.frameSpecialization a.finite_integral_ratio_image hReg x.boundaryHeightBound)⟩

end SmoothHypersurfaces2
