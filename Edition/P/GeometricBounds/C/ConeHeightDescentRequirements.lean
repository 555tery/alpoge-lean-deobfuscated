/- Reading edition
Defines the specialization, reduction, section and height estimates needed to descend a
uniform cone height bound from a bounded model over a number field.
-/

import P.GeometricBounds.C.ConeValuationsAndCoefficientDescent
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField Height Module Real ArithmeticCore.V.Vojta CombinedExplicitBoundsForm ArithmeticModel

def DifferentialField.SurjectsOnSmallElements {n : ℕ} (X : DifferentialField n) {E : Type} [Field E] (val : X.K → E) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] (ρ : E →+* L) (x : L), AlgOfSize2 s (ρ ∘ val ∘ X.τ) x → ∃ a, AlgOfSize2 s X.τ a ∧ ρ (val a) = x

namespace System
variable (Q : System) {n : ℕ} (X : DifferentialField n)

def HasBoundedFrameAndFormRoots (s : ℕ) (x : Fin Q.N → X.K) : Prop := Q.Size2 s ∧ HasBoundedFieldGenerators s X.τ ∧
    Q.IsRealizingPoint X s x ∧ ∀ z ∈ Q.forms2 x,
  X.StructuralData s z.2 ∧ ∀ p ∈ Q.additional_joint_input_proof, ∃ a, AlgOfSize2 s X.τ a ∧ a ^ Q.wt p = z.2 p

def HasScaledLocalRepresentations (x : Fin Q.N → X.K) (s m j L : ℕ) (f : X.K) : Prop := ∀ p, ∀ a ≠ (0 : X.K), Q.pow x p ≠ 0 →
  AlgOfSize2 s X.τ a → (∀ (r : ℕ) (t : Fin r → X.K), X.StructuralData s t → (∀ O, ContainsRationalsAndCoordinates O t →
      Q.ImportedBelow x O a) →
    X.HasDivisorialBound t m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ z ∈ Q.forms2 x, ∀ l, aeval (Q.scale_transfer_props a⁻¹ z.2)
        (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : DifferentialField n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (b : Y.K), Q.IsRescaledChartLift ι x a z l x' z' ∧
        gen (Fin.append x' z') = ⊤ ∧ ι b = Q.pow x p ^ L * a ^ j * f ∧
          Y.HasUnitDivisorialBound (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') m b

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def IsSplitRescaling (x : Fin Q.N → F) (x' : Fin Q.N → E) : Prop := Q.IsPoint2 x' ∧ Q.IsSplitAlong x' ∧
  ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁) (_ : IsScalarTower F E E₁)
    (_ : IsGalois F E₁) (ν : E₁), ν ≠ 0 ∧ algebraMap F E₁ ∘ x = Q.scale_transfer_props ν (algebraMap E E₁ ∘ x')

variable (F) in
def HasGoodReductionAt4 (x : Fin Q.N → E) (v : FinitePlace E) : Prop := ∃ z ∈ Q.forms2 x,
    ∃ p ∈ Q.additional_joint_input_proof, z.2 p ≠ 0 ∧
  ∀ a, a ^ Q.wt p = z.2 p → (∀ p', v (Q.scale_transfer_props a⁻¹ z.2 p') ≤ 1) ∧ (∃ l,
      v (aeval (Q.scale_transfer_props a⁻¹ z.2) (Q.δ z.1 l)) = 1) ∧
    HasBaseFieldValues F v (Set.range (Fin.append (Q.scale_transfer_props a⁻¹ x) (Q.scale_transfer_props a⁻¹ z.2)))

def HasPlaceHeightBound (x : Fin Q.N → E) (h : ℝ) : Prop := ∃ (a : InfinitePlace E → E) (b : FinitePlace E → E),
  (∀ v, Q.RationalPairAbove x v.1 (a v)) ∧ (∀ v, Q.RationalPairAbove x v.1 (b v)) ∧ {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
    ∑ v : InfinitePlace E, v.mult * log (v (a v)) + ∑ᶠ v : FinitePlace E, log (v (b v)) ≤ h

end System

def GoodReductionUnderSplitRescaling : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (S : Set (FinitePlace F)), Q.BoxEstimates → Q.IsSplitRescaling x x' →
      Q.HasGoodReductionOutside x S →
    ∀ v ∉ four_point_height_bound E S, v (Q.W : E) = 1 → Q.HasGoodReductionAt4 F x' v

def HeightDescentFromSplitRescaling : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (h : ℝ), Q.BoxEstimates → Q.IsSplitRescaling x x' → Q.HasPlaceHeightBound x' (finrank F E * h) →
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁), Q.HasPlaceHeightBound (algebraMap F E₁ ∘ x) (finrank F E₁ * h)

def IndependentTupleSpecialization : Prop := ∀ (n : ℕ) (K E : Type) [Field K] [CharZero K] [Field E] [CharZero E] [IsAlgClosed E]
  (τ : Fin n → K) (t : Fin n → E), AlgebraicIndependent ℚ τ → ∃ z : ScaledPoint K E, (∀ l, τ l ∈ z.A ∧ z.val (τ l) = t l) ∧
    ∀ e, ¬ Exceptional2 e t → ∀ f, AlgOfSize2 e τ f → f ∈ z.A

variable (G G' : ℕ → ℕ)

def ExistsNonexceptionalSubframe : Prop := ∀ (g N : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin N → F), N ≤ g →
  ∃ (s n : ℕ) (T : Fin n → Fin N), g ≤ s ∧ n ≤ N ∧ G^[99] s ≤ G' g ∧ ¬ Exceptional2 (G^[99] s) (y ∘ T) ∧
    ∀ p, AlgOfSize2 s (y ∘ T) (y p)

def BoundedGaloisSpecializationModel : Prop := ∀ (s e n : ℕ) (F : Type) [Field F] [NumberField F] (t : Fin n → F), n < s → s ≤ e →
  ¬ Exceptional2 (G e) t → ∃ (X : DifferentialField n) (E : Type) (_ : Field E) (_ : NumberField E) (_ :
      Algebra F E) (z : ScaledPoint X.K E),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.ContainsElementsOfSize z e ∧ z.val ∘ X.τ = algebraMap F E ∘ t ∧
      X.SurjectsOnSmallElements id s ∧ X.SurjectsOnSmallElements z.val s

def GlobalSectionCoordinateSizeBound : Prop := ∀ (s n : ℕ) (Q : System) (L : Type) [Field L] [CharZero L] (t : Fin n →
    L) (x : Fin Q.N → L),
  Q.Size2 s → Q.BoxEstimates → n ≤ s → Q.IsPoint2 x → (∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded2 s P ∧
    aeval (fun o : Option (Fin n) => o.elim (x p) t) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) t) (pderiv none P) ≠ 0) →
    ∀ S b, Q.IsGlobalSection x S b → ∀ l, AlgOfSize2 (G s) t (b l)

def FormsUnderGenericSpecialization : Prop := ∀ s : ℕ, ∃ s₁, s < s₁ ∧ s₁ ≤ G s ∧ ∀ (n : ℕ) (Q : System) (X :
    DifferentialField n) (E : Type) [Field E]
  [CharZero E] (z : ScaledPoint X.K E) (x : Fin Q.N → X.K), Q.Size2 s → Q.BoxEstimates → n ≤ s → X.StructuralData s x →
      X.ContainsElementsOfSize z (G s) →
  X.SurjectsOnSmallElements id s₁ → X.SurjectsOnSmallElements z.val s₁ → Q.IsPoint2 (z.val ∘ x) → Q.IsPoint2 x ∧
      Q.IsSplitAlong x ∧ Q.IsSplitAlong (z.val ∘ x) ∧
    (Q.forms2 x).encard ≤ G s ∧ Q.forms2 (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.forms2 x ∧
      ∀ w ∈ Q.forms2 x, X.StructuralData s₁ w.2 ∧ ∀ p ∈ Q.additional_joint_input_proof, ∃ a, AlgOfSize2 s₁ X.τ a ∧ a ^ Q.wt p = w.2 p

def ExceptionalSpecialization : Prop := ∀ (s e n : ℕ) (Q : System) (F : Type) [Field F] [NumberField F] (x : Fin Q.N → F)
  (p₀ : Fin Q.N) (T : Fin n → Fin Q.N), Q.Size2 s → Q.BoxEstimates → Q.IsPoint2 x → 0 < Q.wt p₀ → x p₀ ≠ 0 → n ≤ s → s ≤ e →
  (¬ Exceptional2 (G e) fun l => Q.pow x (T l) / Q.pow x p₀) →
  (∀ p, AlgOfSize2 s (fun l => Q.pow x (T l) / Q.pow x p₀) (Q.pow x p / Q.pow x p₀)) →
  ∃ (X : DifferentialField n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : ScaledPoint X.K E) (x' : Fin Q.N → X.K),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.ContainsElementsOfSize z e ∧ Q.HasBoundedFrameAndFormRoots X (G s) x' ∧
      Q.IsSplitRescaling x (z.val ∘ x') ∧ Q.forms2 (z.val ∘ x') = (fun w => (w.1, z.val ∘ w.2)) '' Q.forms2 x'

def OrderedRootSelection : Prop := ∀ (s n : ℕ) (Q : System) (X : DifferentialField n) (x : Fin Q.N → X.K) (Γ : Type) [LinearOrder Γ]
  (v : X.K → Γ), Q.BoxEstimates → Q.HasBoundedFrameAndFormRoots X s x → ∃ (a : X.K) (r : ℕ) (c : Fin r →
      X.K), a ≠ 0 ∧ AlgOfSize2 s X.τ a ∧
    X.StructuralData s c ∧ (X.StructuralData (G s) fun i => a / c i) ∧ (∀ i, c i ≠ 0 ∧ v a ≤ v (c i)) ∧
    (∀ O, (ContainsRationalsAndCoordinates O fun i => a / c i) → Q.ImportedBelow x O a) ∧ ∃ z ∈ Q.forms2 x,
        ∀ p ∈ Q.additional_joint_input_proof, z.2 p = 0 ∨
      ∃ a', AlgOfSize2 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v a

def BoundedConeSectionExistence : Prop := ∀ (s n : ℕ) (Q : System) (X : DifferentialField n) (x : Fin Q.N →
    X.K), Q.BoxEstimates → Q.Approximation3 → Q.HasBoundedFrameAndFormRoots X s x →
  ∃ (m j L : ℕ) (f : X.K), 0 < m ∧ 0 < j ∧ 0 < L ∧ m + j + L ≤ G s ∧ s * m ≤ (s + 1) * j ∧ f ≠ 0 ∧
    AlgOfSize2 (G s) X.τ f ∧ Q.HasScaledLocalRepresentations X x s m j L f

def LocalSectionScaleSelection : Prop := ∀ s : ℕ, ∃ s₁, s ≤ s₁ ∧ s₁ ≤ G s ∧ ∀ (s₂ n m j L : ℕ) (Q : System) (X :
    DifferentialField n) (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (z : ScaledPoint X.K E) (x : Fin Q.N → X.K) (f : X.K)
  (p : Fin Q.N), Q.BoxEstimates → Q.HasBoundedFrameAndFormRoots X s x → Q.HasScaledLocalRepresentations X x s₁ m j L f →
      s₁ + j + L ≤ s₂ → f ≠ 0 → AlgOfSize2 s₂ X.τ f →
  X.ContainsElementsOfSize z (G s₂) → Q.forms2 (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.forms2 x → Q.pow x p ≠ 0 →
    (∀ v : InfinitePlace E, ∃ a, AlgOfSize2 s X.τ a ∧ Q.RationalPairAbove (z.val ∘ x) v.1 (z.val a) ∧
      X.HasBoundedLocalWitness X.HasDivisorialBound z.val (.inl v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ v : FinitePlace E,
    (∃ a, AlgOfSize2 s X.τ a ∧ Q.RationalPairAbove (z.val ∘ x) v.1 (z.val a) ∧
      X.HasBoundedLocalWitness X.HasDivisorialBound z.val (.inr v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧
          (Q.HasGoodReductionAt4 F (z.val ∘ x) v →
    ∃ a, AlgOfSize2 s X.τ a ∧ Q.RationalPairAbove (z.val ∘ x) v.1 (z.val a) ∧ X.HasFinitePlaceModel z F v
        (G s₂) m (Q.pow x p ^ L * a ^ j * f))

def SpecializedModelHeightBound : Prop := ∀ (s n : ℕ) (Q : System) (X : DifferentialField n) (F E : Type)
    [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] [IsGalois F E] (z : ScaledPoint X.K E) (x : Fin Q.N → X.K) (S : Set (FinitePlace F)), Q.BoxEstimates →
  Q.Approximation3 → Q.HasBoundedFrameAndFormRoots X s x → X.Over z F s → finrank ℚ E ≤ s → X.ContainsElementsOfSize z (G s) → S.Finite →
  Q.forms2 (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.forms2 x →
  (∀ v ∉ four_point_height_bound E S, v (Q.W : E) = 1 → Q.HasGoodReductionAt4 F (z.val ∘ x) v) →
    Q.HasPlaceHeightBound (z.val ∘ x) (finrank F E * ((1 + 1 / (s + 1)) * (primeSum2 S + log |(discr F : ℝ)|) + G s))

def GoodReductionFromPlaceFacts : Prop := FinitePlaceFacts → SystemScalingProperties → UniformizerAndRestrictionFacts →
    BaseValuesAfterSimpleRoot → GoodReductionUnderSplitRescaling
def HeightDescentFromPlaceFacts : Prop := ProductFormulaProperties → FinitePlaceFacts → SystemScalingProperties →
    UniformizerAndRestrictionFacts → HeightDescentFromSplitRescaling
def IndependentSpecializationAtJump : Prop := ∀ G, Good G → ExistsNonexceptionalSubframe G (jump2 G)
def GaloisModelFromSpecialization : Prop := V.LogJacobianBounds.DualDerivationsExist2 →
    V.LogJacobianBounds.DerivationBasisExtensionality → IndependentTupleSpecialization → ∀ G G', Lift G G' →
  Size2.BoxEstimates G → BoundedAlgebraicElementCount G → PlaceResidueProperties G → BoundedGaloisSpecializationModel G'
def SectionCoordinateBoundFromSize : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → GlobalSectionCoordinateSizeBound G'
def SpecializedFormsFromCoordinateBounds : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G →
    BoundedAlgebraicElementCount G → PlaceResidueProperties G → GlobalSectionCoordinateSizeBound G →
    FormsUnderGenericSpecialization G'
def FrameReductionImplication : Prop := SystemScalingProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G →
    PlaceResidueProperties G → BoundedGaloisSpecializationModel G →
  FormsUnderGenericSpecialization G → ExceptionalSpecialization G'
def RootSelectionFromSize : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → OrderedRootSelection G'
def ConeSectionFromBoundedSection : Prop := CoordinateFieldEmbeddingFacts → SystemScalingProperties →
    NormalizedPointSectionBound → ∀ G G', Lift G G' → Size2.BoxEstimates G → PointExpansionDescent G →
  OrderedRootSelection G → BoundedNonzeroSection G → BoundedConeSectionExistence G'
def LocalScalesFromRootSelection : Prop := CoordinateFieldEmbeddingFacts → ∀ G G', Lift G G' → Size2.BoxEstimates G →
    PlaceResidueProperties G → OrderedRootSelection G → LocalSectionScaleSelection G'
def ModelHeightFromLocalSectionBounds : Prop := ProductFormulaProperties → FinitePlaceFacts → ∀ G G', Lift G G' →
    Size2.BoxEstimates G → BoundedAlgebraicElementCount G → PlaceResidueProperties G →
  BoundedConeSectionExistence G → LocalSectionScaleSelection G → GlobalLogNormSumBound G → SpecializedModelHeightBound G'
def UniformHeightFromModelDescent : Prop := FinitePlaceFacts → GoodReductionUnderSplitRescaling →
    HeightDescentFromSplitRescaling → ∀ G G', Good G → ExistsNonexceptionalSubframe G G' →
  ExceptionalSpecialization G → SpecializedModelHeightBound G → UniformConeHeightBound G'

end ArithmeticCore.MilnorWood2.Cone
