/- Reading edition
States the intermediate propositions of the pair argument, covering subspace divisors,
power dimension growth, pair norm properties and covolumes, conjugate transport families,
and their reduction implications to the core.
-/

import P.Arithmetic.C.ConjugatePairTransportData

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def RatiosGenerateField : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (E : Divisor2 k F)
  (U : Submodule k F), U ≤ riemannRochSpace2 k E → E.indexWeight + 2 < 2 * finrank k U → 2 ≤ finrank k U →
    adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} = ⊤

def ComponentGermUniqueness : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsCurveFunctionField k F]
  [IsCurveFunctionField k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), AdmissibleFramePair X X' g U →
  2 * g + 1 < finrank k U → ∃ n : ℕ, ∃ p ∈ U ^ n, p.1 ≠ 0 ∧ p.2 = 0

def FirstDivisorDegreeReduction : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsCurveFunctionField k F]
  [IsCurveFunctionField k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), AdmissibleFramePair X X' g U →
  2 * g + 1 < finrank k U → ∀ E E', U.map (.fst k F F') ≤ riemannRochSpace2 k E → IsBasePointFree (U.map (.snd k F F')) E' →
    ∃ U₁ ≤ U, ∃ E₁ : Divisor2 k F, finrank k U₁ + 1 = finrank k U ∧ E₁.indexWeight + 1 = E.indexWeight ∧
      U₁.map (.fst k F F') ≤ riemannRochSpace2 k E₁ ∧ IsBasePointFree (U₁.map (.snd k F F')) E'

def DivisorFromSubspace : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ), U ≤ X.R 2 0 → 3 * genus2 k F ≤ finrank k U + c + 3 → c + 4 ≤ genus2 k F →
    ∃ E, IsBasePointFree U E ∧ 4 * (genus2 k F : ℤ) - 4 - c ≤ E.indexWeight ∧ E.indexWeight ≤ 4 * (genus2 k F : ℤ) - 4

def RelativeHeightBounds : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (U : Submodule k F)
  (E E₀ : Divisor2 k F), IsBasePointFree U E → 2 ≤ finrank k U → ∃ s ∈ U, ∃ s' ∈ U, ∃ Γ : Finset (Place5 k F), s ≠ 0 ∧ s' ≠ 0 ∧
    (Γ.card : ℤ) = E.indexWeight ∧ ∀ P ∈ Γ, E₀ P = 0 ∧ P.order3 s = 1 ∧ P.order3 s' = 0

def ExistsLargeSeparatingFifthPowerSubspace : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ) (Γ : Finset (Place5 k F)), U ≤ X.R 2 0 → 3 * genus2 k F ≤ finrank k U + c + 3 →
  100 ≤ genus2 k F → Γ.card ≤ 4 * genus2 k F → (∀ P ∈ Γ, X.K P = 0) →
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W, (∀ P ∈ Γ, P.OrderAtLeast3 0 w) ∧
      ((∀ P ∈ Γ, P.OrderAtLeast3 1 w) → w = 0)

def PencilPowerProductRankBound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (s s' : F)
  (Γ : Finset (Place5 k F)) (W : Submodule k F) (n : ℕ), s ≠ 0 → s' ≠ 0 → (∀ P ∈ Γ, P.order3 s = 1 ∧ P.order3 s' = 0) →
  Module.Finite k W → (∀ w ∈ W, (∀ P ∈ Γ, P.OrderAtLeast3 0 w) ∧ ((∀ P ∈ Γ, P.OrderAtLeast3 1 w) → w = 0)) →
    (n + 1) * finrank k W ≤ finrank k (Submodule.span k {s, s'} ^ n * W : Submodule k F)

def MixedPowerProductRankBound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F)
  (U U₁ : Submodule k F) (c : ℕ) (E : Divisor2 k F), U ≤ X.R 2 0 → U₁ ≤ U → 3 * genus2 k F ≤ finrank k U + c + 3 →
  100 ≤ genus2 k F → IsBasePointFree U₁ E → 2 ≤ finrank k U₁ → 4 * (genus2 k F : ℤ) - 4 - c ≤ E.indexWeight →
  E.indexWeight ≤ 4 * (genus2 k F : ℤ) - 4 →
    96 * (4 * (genus2 k F : ℤ) - 4 - 26 * c) ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F)

def PowerDimensionGrowth2 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsCurveFunctionField k F]
  [IsCurveFunctionField k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), AdmissibleFramePair X X' g U →
  ∀ c, 3 * g ≤ finrank k U + c + 3 → 100 * c ≤ g → 1000 ≤ g → 400 * g ≤ finrank k (U ^ 100 : Submodule k _)

def FrameTwistExistence : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) (σ : k ≃+* k),
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : IsCurveFunctionField k F') (X' : Frame k F') (j : F ≃+* F'),
    (∀ c, j (algebraMap k F c) = algebraMap k F' (σ c)) ∧ genus2 k F' = genus2 k F ∧
      ∀ n q, q ∈ X.R n 0 ↔ j q ∈ X'.R n 0

def SpanGaugeMappingBounds : Prop := ∀ (Ω V V' V'' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  [AddCommGroup V''] [Module Ω V''] (b : Valuation Ω ℝ≥0) (A : Set V),
  (∀ (ν : V' → ℝ≥0) (W' : Submodule Ω V') (f : V →ₗ[Ω] V') (s : ℝ≥0), HasOrthogonalBasis b ν W' → (∀ v ∈ A, f v ∈ W' ∧ ν (f v) ≤ s) →
    ∀ v ∈ Submodule.span Ω A, ν (f v) ≤ s * spanGauge b A v) ∧
  (∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ v ∈ A, ∃ c : Fin r → Ω, (∀ i, b (c i) ≤ 1) ∧ v = ∑ i, c i • e i) → IsOrthonormal2 b (spanGauge b A) e) ∧
  (∀ A₁ : Set V, A ⊆ A₁ → ∀ v ∈ Submodule.span Ω A, spanGauge b A₁ v ≤ spanGauge b A v) ∧
  ∀ (A' : Set V') (A'' : Set V'') (f : V →ₗ[Ω] V' →ₗ[Ω] V''), (∀ v ∈ A, ∀ v' ∈ A', f v v' ∈ A'') →
    ∀ v ∈ Submodule.span Ω A, ∀ v' ∈ Submodule.span Ω A', spanGauge b A'' (f v v') ≤ spanGauge b A v * spanGauge b A' v'

def MovingAutomorphismMomentBound : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ N : FiniteIntermediateField L t,
  (∀ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) → IsAdmissiblePlaceFunction (symmetricScale N σ)) ∧ (finrank L⟮t⟯ N.1 = 1 → N.degreeDefect = -2) ∧
  (finrank L⟮t⟯ N.1 ≠ 1 →
    ∃ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) ∧ N.degreeDefect + 2 ≤ finrank L⟮t⟯ N.1 * mean2 (symmetricScale N σ))

def SubspaceDegreeEstimates : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ (V : Type) [AddCommGroup V]
  [Module Ω V] (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V), HasGaloisOrthonormalBasis ν W →
  (∀ a ε : ℝ, 0 < ε → 0 ≤ a → (∀ W' ≤ W, avgLogCovolume ν W' ≤ 0) →
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - avgLogCovolume ν W ∧ IsSlopeBounded ν U (a + ε)) ∧
  (∀ ν' a, HasGaloisOrthonormalBasis ν' W → (∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) → IsSlopeBounded ν W a → IsSlopeBounded ν' W a) ∧
  (∀ a : ℝ, (∀ v ∈ W, v ≠ 0 → vectorDegree ν v ≤ a) → avgLogCovolume ν W ≤ finrank Ω W * a) ∧ avgLogCovolume ν (⊥ : Submodule Ω V) = 0

def SemilinearNormTransport : Prop := ForAllTransportData fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  LinearIndependent Ω (j ∘ e) ∧ HasGaloisOrthonormalBasis ν' (.span Ω (Set.range (j ∘ e))) ∧
  avgLogCovolume ν' (.span Ω (Set.range (j ∘ e))) = avgLogCovolume ν (.span Ω (Set.range e)) ∧
  (∀ v, v ∈ Submodule.span Ω (Set.range e) ↔ j v ∈ Submodule.span Ω (Set.range (j ∘ e))) ∧
  (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → vectorDegree ν' (j v) = vectorDegree ν v) ∧
  ∀ N' : FiniteIntermediateField L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 → IsGaloisEquivariantNormFamily N' ν e ∧ IsGaloisEquivariantNormFamily N' ν' (j ∘ e)

def PairNormProperties : Prop := ForAllTransportData fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e => ∀ b,
  Submodule.span Ω (graphBallUnion N σ j ν ν' e b) = both Ω j e ∧ HasOrthogonalBasis b.1 (pairTensorNorm N σ j ν ν' e b) (both Ω j e) ∧
  drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pairTensorNorm N σ j ν ν' e b) (both Ω j e) = r * symmetricScale N σ b ∧
  ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ pairTensorNorm N σ j ν ν' e b p ∧
    Real.exp (-symmetricScale N σ b) * pairTensorNorm N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0)

def PairNormCovolume : Prop := ForAllTransportData fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  HasGaloisOrthonormalBasis (pairTensorNorm N σ j ν ν' e) (both Ω j e) ∧
  avgLogCovolume (pairTensorNorm N σ j ν ν' e) (both Ω j e) = 2 * avgLogCovolume ν (.span Ω (Set.range e)) - r * mean2 (symmetricScale N σ) ∧
  ∀ J ≤ both Ω j e, ∀ a : ℝ, (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → vectorDegree ν v ≤ a) →
    avgLogCovolume (pairTensorNorm N σ j ν ν' e) J + (finrank Ω J - r : ℝ) * mean2 (symmetricScale N σ) ≤ finrank Ω J * a

def GraphSubspaceDegreeBounds : Prop := ForAllTransportData fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  (∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) →
  2 * avgLogCovolume ν (.span Ω (Set.range e)) ≤ avgLogCovolume (pairTensorNorm N σ j ν ν' e) (.span Ω (Set.range fun i => (e i, j (e i)))) ∧
  ∀ W' ≤ Submodule.span Ω (Set.range fun i => (e i, j (e i))), avgLogCovolume (pairTensorNorm N σ j ν ν' e) W' ≤ 0

def Dual : Prop := forAllCopyFamilies fun _ Ω F _ _ _ _ _ _ _ C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, SpanningDerivationFamily C d₀ d a₀ a →
  ∃ e : Fin r → F, LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = .span Ω {q | q ∈ C.X.R 2 0 ∧ derivationResidueSum C.X a₀ q = 0} ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ c : Fin r → Ω, ∑ l, c l • e l ∈ C.X.R 2 0 ∧ derivationResidueSum C.X a₀ (∑ l, c l • e l) = 0 ∧
      ∀ i, derivationResidueSum C.X (a i) (∑ l, c l • e l) = c i

def ConjugateTransportFamily : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (F' : Type) [Field F'] [Algebra Ω F']
  (j : F ≃+* F'), (∃ c ∈ C.N.1, σ c ≠ c) → (∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) →
  ∃ ν' : ℤ → NormalizedPlace L t → F' → ℝ≥0,
  (∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → SemilinearGraphData C.N σ j.toAddEquiv (C.hat n) (ν' n) e ∧
      ∀ q, q ∈ intermediateFieldSpan C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q) ∧
  ∀ (r : ℕ) (e : Fin r → F) (U : Submodule Ω (F × F')) (a : ℝ), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R 2 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → U ≤ both Ω j.toAddEquiv e → IsSlopeBounded (pairTensorNorm C.N σ j.toAddEquiv (C.hat 2) (ν' 2) e) U a →
    ∀ n : ℕ, ∃ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f ∧
      Submodule.span Ω (Set.range f) = C.X.R (2 * (n + 1)) 0 ∧ (∀ γ i, C.ρ γ (f i) = f i) ∧
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
      IsSlopeBounded (pairTensorNorm C.N σ j.toAddEquiv (C.hat (2 * (n + 1))) (ν' (2 * (n + 1))) f) (U ^ (n + 1)) ((n + 1) * a)

def RatiosGenerateFieldOfCurveFacts : Prop := FunctionFieldInputs → RatiosGenerateField
def GermUniquenessOfRatioGeneration : Prop := FunctionFieldInputs → RatiosGenerateField → ComponentGermUniqueness
def DegreeReductionOfGermUniqueness : Prop := FunctionFieldInputs → ComponentGermUniqueness → FirstDivisorDegreeReduction
def DivisorFromSubspaceReduction : Prop := FunctionFieldInputs → DivisorFromSubspace
def RelativeHeightBoundsOfCurveFacts : Prop := FunctionFieldInputs → RelativeHeightBounds
def VanishingSubspaceReduction : Prop := FunctionFieldInputs → ExistsLargeSeparatingFifthPowerSubspace
def PencilPowerRankBoundOfCurveFacts : Prop := FunctionFieldInputs → PencilPowerProductRankBound
def MixedPowerRankBoundOfPencilBound : Prop := FunctionFieldInputs → RelativeHeightBounds → ExistsLargeSeparatingFifthPowerSubspace → PencilPowerProductRankBound → MixedPowerProductRankBound
def PowerGrowthReduction : Prop := FunctionFieldInputs → FirstDivisorDegreeReduction → DivisorFromSubspace → MixedPowerProductRankBound → PowerDimensionGrowth2
def LocalPointDataOfCurveFacts : Prop := FunctionFieldInputs → FrameTwistExistence
def AsymptoticRestrictionStatement : Prop := SpanGaugeMappingBounds
def MovingMomentBoundOfFieldFacts : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → MovingAutomorphismMomentBound
def SubspaceDegreeEstimatesOfValuationFacts : Prop := NormMeanDegreeAxioms → SubspaceDegreeEstimates
def GradedTranslationSpaceOfValuationFacts : Prop := NormMeanDegreeAxioms → SemilinearNormTransport
def PairNormReduction : Prop := NormMeanDegreeAxioms → SpanGaugeMappingBounds → SemilinearNormTransport → PairNormProperties
def PairCovolumeReduction : Prop := NormMeanDegreeAxioms → MovingAutomorphismMomentBound → SubspaceDegreeEstimates → SemilinearNormTransport → PairNormProperties → PairNormCovolume
def SignedSumReduction : Prop := NormMeanDegreeAxioms → SpanGaugeMappingBounds → MovingAutomorphismMomentBound → SubspaceDegreeEstimates → SemilinearNormTransport → PairNormProperties → PairNormCovolume → GraphSubspaceDegreeBounds
def DualOfPairing : Prop := FunctionFieldInputs → DerivationLiftProperty → Dual
def ConjugateTransportReduction : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → SpanGaugeMappingBounds → SubspaceDegreeEstimates → SemilinearNormTransport → PairNormProperties → PairNormCovolume → ConjugateTransportFamily
def CoreOfAuxiliaryResults : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → HeightGrowthBounds → Count2 → PowerDimensionGrowth2 → FrameTwistExistence → MovingAutomorphismMomentBound → SubspaceDegreeEstimates →
  SemilinearNormTransport → PairNormCovolume → GraphSubspaceDegreeBounds → Dual → ConjugateTransportFamily → Core

end ArithmeticCore.ValuedFunctionFields.Pair
