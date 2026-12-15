/- Reading edition
Defines local frame contributions at number field places and formulates how
specialization, ramification corrections and height estimates combine into a global
logarithmic bound.
-/

import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation
import P.GeometricBounds.S.SuperellipticHeightReductionChain

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField Height Module Real ArithmeticCore.V.Vojta CombinedExplicitBoundsForm ArithmeticModel

abbrev IndexSet (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace IndexSet
variable {F : Type} [Field F] [NumberField F]

def norm : IndexSet F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def logNorm2 : IndexSet F → ℝ
  | .inl _ => 0
  | .inr v => log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : IndexSet F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

open Classical in
def nonUnitLogNorm {ι : Type} (w : IndexSet F) (u : ι → F) : ℝ := if ∃ i, w.norm (u i) ≠ 1 then w.logNorm2 else 0
end IndexSet

def factorialPNat (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩

structure ScaledPoint (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def ScaledPoint.val {K F : Type} [Field K] [Field F] (z : ScaledPoint K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

section
variable (F : Type) {E : Type} [Field F] [Field E] [Algebra F E]

def HasBaseFieldValues (v : E → ℝ) (T : Set E) : Prop := ∀ a ∈ IntermediateField.adjoin F T, ∃ b : F, v a = v (algebraMap F E b)

def IsAdmissiblePlaceCorrection [NumberField E] (v : FinitePlace E) (c : ℝ) : Prop :=
  ∃ a ≠ (0 : F), v (algebraMap F E a) < 1 ∧ c ≤ IndexSet.logNorm2 (.inr v) + log (v (algebraMap F E a))
end

namespace DifferentialField
variable {n : ℕ} (X : DifferentialField n) {E : Type} [Field E] (z : ScaledPoint X.K E)

def ContainsElementsOfSize (e : ℕ) : Prop := ∀ f, AlgOfSize2 e X.τ f → f ∈ z.A
def IsFrame2 (s : ℕ) (u : Fin n → X.K) : Prop := (∀ l, AlgOfSize2 s X.τ (u l)) ∧ placeVolumeSum X.D u ≠ 0
def Over (F : Type) [Field F] [Algebra F E] (s : ℕ) : Prop := n ≤ s ∧ (∀ l, z.val (X.τ l) ∈ (algebraMap F E).range) ∧
  ∃ (r : ℕ) (w : Fin r → X.K), X.StructuralData s w ∧ gen w = ⊤ ∧ IntermediateField.adjoin F (Set.range (z.val ∘ w)) = ⊤

variable [NumberField E]

def parameterLogHeight : ℝ := logHeight (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E)
def localFrameContribution (w : IndexSet E) (u : Fin n → X.K) : ℝ := log (w.norm (z.val (placeVolumeSum X.D u))) -
    w.nonUnitLogNorm (z.val ∘ u)
def unitEdge (w : IndexSet E) (m : ℕ) (b : X.K) : ℝ := log⁺ (w.norm (z.val b)) + 2 * m * ∑ l, log⁺ (w.norm (z.val (X.τ l)))
def HasBoundedLocalWitness (P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop) (val : X.K → E) (w : IndexSet E) (s m : ℕ) (b : X.K) : Prop :=
  b ≠ 0 ∧ AlgOfSize2 s X.τ b ∧ ∃ (r : ℕ) (t : Fin r → X.K), X.StructuralData s t ∧ (∀ j, w.norm (val (t j)) ≤ 1) ∧ P t m b
def HasFinitePlaceModel (F : Type) [Field F] [Algebra F E] (v : FinitePlace E) (s m : ℕ) (b : X.K) : Prop :=
  ∃ (Y : DifferentialField n) (ι : Y.K →+* X.K) (r : ℕ) (w : Fin r → Y.K) (b' : Y.K), ι ∘ Y.τ = X.τ ∧ Y.StructuralData s w ∧ gen w = ⊤ ∧
    HasBaseFieldValues F v (Set.range (z.val ∘ ι ∘ w)) ∧ ι b' = b ∧ Y.HasBoundedLocalWitness Y.HasUnitDivisorialBound
        (z.val ∘ ι) (.inr v) s m b'
end DifferentialField

def ProductFormulaProperties : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : IndexSet F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : IndexSet F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.logNorm2 ∧
    (w.bound N ≠ 1 → w.logNorm2 ≤ log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : IndexSet F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : IndexSet F, log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : IndexSet F, log (w.bound N) = 2 * finrank ℚ F * log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : IndexSet F, log (⨆ i, w.norm (x i))

def UniformizerAndRestrictionFacts : Prop := ∀ (E : Type) [Field E] [NumberField E] (v : FinitePlace E),
  (∃ ϖ ≠ (0 : E), v ϖ < 1 ∧ log (v ϖ) = -IndexSet.logNorm2 (.inr v) ∧ ∀ x, v x < 1 → v x ≤ v ϖ) ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F E], ∃ (w : FinitePlace F) (k : ℕ), 0 < k ∧ v ∈ four_point_height_bound E {w} ∧
    ∀ x, v (algebraMap F E x) = w x ^ k

def BaseValuesAfterSimpleRoot : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (v : FinitePlace E)
  (T : Set E) (θ : E) (P : Polynomial E), HasBaseFieldValues F v T → P.Monic →
  (∀ i, P.coeff i ∈ IntermediateField.adjoin F T ∧ v (P.coeff i) ≤ 1) → P.eval θ = 0 → v (P.derivative.eval θ) = 1 →
    HasBaseFieldValues F v (insert θ T)

def ExtensionDiscriminantBound : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (S : Set (FinitePlace F)) (N : ℕ), S.Finite → 0 < N → ∃ c : FinitePlace E → ℝ, c.support.Finite ∧
    (∀ v, (v ∈ four_point_height_bound E S ∨ v (N : E) ≠ 1 → c v = IndexSet.logNorm2 (.inr v)) ∧
        (HasBaseFieldValues F v Set.univ → 0 ≤ c v) ∧
      ∀ c', IsAdmissiblePlaceCorrection F v c' → c' ≤ c v) ∧
    ∑ᶠ v, c v + log |(discr E : ℝ)| ≤
      finrank F E * (primeSum2 S + log |(discr F : ℝ)|) + finrank ℚ E * (log N + log (finrank F E))

variable (G : ℕ → ℕ)

def GeneratorHeightFrameSumBound : Prop := ∀ (s n r : ℕ) (X : DifferentialField n) (x : Fin (r + 1) → X.K),
    x 0 = 1 → (∀ b, x b ≠ 0) → gen x = ⊤ →
  (∀ l, ∃ b, x b = X.τ l) → X.StructuralData s x → ∀ (E : Type) [Field E] [NumberField E] (z : ScaledPoint X.K E),
  X.ContainsElementsOfSize z (G (s + finrank ℚ E)) → Exceptional2 (G (s + finrank ℚ E)) (z.val ∘ X.τ) ∨ ∀ ℓ : IndexSet E → ℝ,
    ℓ.support.Finite → (∀ w, ∃ u, X.IsFrame2 s u ∧ ℓ w ≤ X.localFrameContribution z w u + log (w.bound (factorialPNat s))) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ x) + (log |(discr E : ℝ)| + G (s + finrank ℚ E))

def LocalFrameEstimates : Prop := ∀ (s n m : ℕ) (X : DifferentialField n) (b : X.K) (E : Type) [Field E]
    [NumberField E] (z : ScaledPoint X.K E)
  (w : IndexSet E), HasBoundedFieldGenerators s X.τ → m ≤ s → X.ContainsElementsOfSize z (G s) →
  (X.HasBoundedLocalWitness X.HasDivisorialBound z.val w s m b → ∃ u, X.IsFrame2 (G s) u ∧
    log (w.norm (z.val b)) ≤ m * (X.localFrameContribution z w u + w.logNorm2) + log (w.bound (factorialPNat (G s)))) ∧
  (X.HasBoundedLocalWitness X.HasUnitDivisorialBound z.val w s m b → ∃ u, X.IsFrame2 (G s) u ∧
    log (w.norm (z.val b)) ≤ m * X.localFrameContribution z w u + log (w.bound (factorialPNat (G s))) + X.unitEdge z w m b / (s + 1))

def PlaceResidueProperties : Prop := ∀ (s n : ℕ) (X : DifferentialField n) (E : Type) [Field E] (z : ScaledPoint X.K E),
    n ≤ s → X.ContainsElementsOfSize z (G s) →
  ¬ Exceptional2 s (z.val ∘ X.τ) ∧ (∀ x ≠ (0 : X.K), AlgOfSize2 s X.τ x → z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹) ∧
  ∀ (ι : Type) [Fintype ι] (w : ι → X.K), (∀ i, AlgOfSize2 s X.τ (w i)) →
    (∀ p : MvPolynomial ι ℤ, z.val (aeval w p) = aeval (z.val ∘ w) p ∧
      (Bounded2 s p → aeval (z.val ∘ w) p = 0 → aeval w p = 0)) ∧
    (Fintype.card ι ≤ s → ∀ x ∈ gen w, AlgOfSize2 s X.τ x → z.val x ∈ Subfield.closure (Set.range (z.val ∘ w)))

def LocalHeightBound3 : Prop := ∀ (s n : ℕ) (X : DifferentialField n) (E : Type) [Field E] [NumberField E] (z :
    ScaledPoint X.K E), n ≤ s →
  X.ContainsElementsOfSize z (G s) → ∃ c : IndexSet E → ℝ, c.support.Finite ∧ ∑ᶠ w, c w ≤ G s * (finrank ℚ E + X.parameterLogHeight z) ∧
    ∀ w, 0 ≤ c w ∧ ∀ x, AlgOfSize2 s X.τ x → log (w.norm (z.val x)) ≤ c w

def PoleRemoval : Prop := ∀ (s n : ℕ) (X : DifferentialField n) (E : Type) [Field E] [NumberField E] (z :
    ScaledPoint X.K E) (v : FinitePlace E)
  (u : Fin n → X.K) (x : X.K), HasBoundedFieldGenerators s X.τ → X.ContainsElementsOfSize z (G s) →
      v ((G s).factorial : E) = 1 → X.IsFrame2 s u →
  (∀ l, v (z.val (u l)) = 1) → AlgOfSize2 s X.τ x → 1 < v (z.val x) → ∃ u' c, X.IsFrame2 (G s) u' ∧ c ∈ gen u ∧
    AlgOfSize2 (G s) X.τ c ∧ placeVolumeSum X.D u = c * placeVolumeSum X.D u' ∧ v (z.val c) < 1

def BaseValuesFromBoundedIntegrality : Prop := ∀ (s n : ℕ) (X : DifferentialField n) (F E : Type) [Field F]
    [Field E] [NumberField E] [Algebra F E]
  (z : ScaledPoint X.K E) (v : FinitePlace E), X.Over z F s → X.ContainsElementsOfSize z (G s) →
  (∀ x, AlgOfSize2 (G s) X.τ x → v (z.val x) ≤ 1) → HasBaseFieldValues F v Set.univ

def RegularFrameBoundOverGenerators : Prop := ∀ (s n m : ℕ) (X : DifferentialField n) (b : X.K) (F E : Type)
    [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : ScaledPoint X.K E) (v : FinitePlace E), n ≤ s → m ≤ s → X.ContainsElementsOfSize z (G s) →
  v ((G s).factorial : E) = 1 → X.HasFinitePlaceModel z F v s m b → ∃ u c, X.IsFrame2 (G s) u ∧
    HasBaseFieldValues F v (Set.range (z.val ∘ u)) ∧ (c = 0 ∧ (∀ l, v (z.val (u l)) = 1) ∨ IsAdmissiblePlaceCorrection F v c) ∧
      log (v (z.val b)) ≤ m * (X.localFrameContribution z (.inr v) u + c) + X.unitEdge z (.inr v) m b / (s + 1)

def RegularFrameBoundOverField : Prop := ∀ (s n m : ℕ) (X : DifferentialField n) (b : X.K) (F E : Type) [Field F]
    [Field E] [NumberField E]
  [Algebra F E] (z : ScaledPoint X.K E) (v : FinitePlace E), X.Over z F s → m ≤ s → X.ContainsElementsOfSize z (G s) →
  v ((G s).factorial : E) = 1 → X.HasFinitePlaceModel z F v s m b → ∃ u c, X.IsFrame2 (G s) u ∧
    (c = 0 ∧ HasBaseFieldValues F v Set.univ ∨ IsAdmissiblePlaceCorrection F v c) ∧
      log (v (z.val b)) ≤ m * (X.localFrameContribution z (.inr v) u + c) + X.unitEdge z (.inr v) m b / (s + 1)

def CoordinateHeightFrameSumBound : Prop := ∀ (s n : ℕ) (X : DifferentialField n) (E : Type) [Field E]
    [NumberField E] (z : ScaledPoint X.K E), HasBoundedFieldGenerators s X.τ →
  finrank ℚ E ≤ s → X.ContainsElementsOfSize z (G s) → ∀ ℓ : IndexSet E → ℝ, ℓ.support.Finite →
    (∀ w, ∃ u, X.IsFrame2 s u ∧ ℓ w ≤ X.localFrameContribution z w u + log (w.bound (factorialPNat s))) →
      ∑ᶠ w, ℓ w ≤ X.parameterLogHeight z / (s + 1) + log |(discr E : ℝ)| + G s

def GlobalLogNormSumBound : Prop := ∀ s : ℕ, ∃ N : ℕ, s.factorial ∣ N ∧ ∀ (n m : ℕ) (X : DifferentialField n) (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (z : ScaledPoint X.K E) (S : Set (FinitePlace F))
  (b : IndexSet E → X.K), X.Over z F s → 0 < m → m ≤ s → finrank ℚ E ≤ s → X.ContainsElementsOfSize z (G s) → S.Finite →
  {w : IndexSet E | w.norm (z.val (b w)) ≠ 1}.Finite → (∀ v, X.HasBoundedLocalWitness X.HasDivisorialBound z.val
      (.inl v) s m (b (.inl v))) →
  (∀ v : FinitePlace E, (v ∈ four_point_height_bound E S ∨ v (N : E) ≠ 1 →
      X.HasBoundedLocalWitness X.HasDivisorialBound z.val (.inr v) s m (b (.inr v))) ∧
    (v ∉ four_point_height_bound E S → v (N : E) = 1 → X.HasFinitePlaceModel z F v s m (b (.inr v)))) →
    ∑ᶠ w : IndexSet E, log (w.norm (z.val (b w))) ≤
      m * (finrank F E * (primeSum2 S + log |(discr F : ℝ)|)) + X.parameterLogHeight z + G s

def BranchTotalsFromRamification : Prop := FinitePlaceFacts → DiscriminantRamificationBound →
    Curves2.conductorSumLowerBound → UniformizerAndRestrictionFacts → ExtensionDiscriminantBound
def SimpleRootFromUniformizerFacts : Prop := UniformizerAndRestrictionFacts → BaseValuesAfterSimpleRoot
def ResidueBoundsFromBoxEstimates : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G'
def LocalMajorantsFromDenominators : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → CommonDenominatorBound2 G →
    PlaceResidueProperties G → LocalHeightBound3 G'
def DerivationDetReduction : Prop := DerivationDetCriterion → ∀ G G', Lift G G' → Size2.BoxEstimates G →
    PlaceResidueProperties G → PoleRemoval G'
def BaseValuesFromSimpleRoots : Prop := BaseValuesAfterSimpleRoot → ∀ G G', Lift G G' → Size2.BoxEstimates G →
    BoundedGeneratorExistence G → PlaceResidueProperties G →
  BaseValuesFromBoundedIntegrality G'
def GeneratorFrameBoundFromLocalBounds : Prop := CoordinateFieldEmbeddingFacts → UniformizerAndRestrictionFacts →
    ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G → LocalFrameEstimates G →
  RegularFrameBoundOverGenerators G'
def FieldFrameBoundFromImprovement : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G →
    PlaceResidueProperties G → PoleRemoval G → BaseValuesFromBoundedIntegrality G →
  RegularFrameBoundOverGenerators G → RegularFrameBoundOverField G'
def CoordinateSumFromGeneratorSum : Prop := ProductFormulaProperties → BoundedGeneratingCoordinates → ∀ G G',
    Lift G G' → PlaceResidueProperties G → LocalHeightBound3 G → GeneratorHeightFrameSumBound G →
  CoordinateHeightFrameSumBound G'
def GlobalSumFromLocalFrameBounds : Prop := ProductFormulaProperties → CoordinateFieldEmbeddingFacts →
    ExtensionDiscriminantBound → ∀ G G', Lift G G' → LocalHeightBound3 G → LocalFrameEstimates G →
  RegularFrameBoundOverField G → CoordinateHeightFrameSumBound G → GlobalLogNormSumBound G'

end ArithmeticCore.MilnorWood2.Cone
