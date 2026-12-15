/- Reading edition
Combines height estimates, ultrafilter evaluations, field generation, derivations and
rational place sums to establish three arithmetic prerequisites for prime selection.
-/

module
public import P.Vojta.U.UltraproductPrimeSelectionFramework
public import P.Vojta.L.LogJacobianSpecializationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Assumptions2
open NumberField Module StatementData Filter MvPolynomial

def DegreeEstimates : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def PlaceResidueProperties : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : BoundedUltraproduct U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det

def PolynomialBoundSubfield : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : BoundedUltraproduct U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.SmallHeight x

def FiniteSetPointRealization : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : BoundedUltraproduct U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : RationalPoint2 K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)

def LowHeightRelationExclusion : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : BoundedUltraproduct U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.SmallHeight y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0

def GeneratedFieldPresentation : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)

def DerivationBasisExpansion : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → LogJacobianBounds.IsDualDerivationFamily κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def FiniteConstantFieldDescent : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (integerShift : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), integerShift.FG ∧ (⊤ : IntermediateField integerShift K₀).FG ∧ IsTranscendenceBasis integerShift T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ integerShift, j x ∈ κ

def DualDerivationEmbeddingCompatibility : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (integerShift : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis integerShift T₀ → (∀ x ∈ integerShift, j x ∈ κ) → LogJacobianBounds.IsDualDerivationFamily integerShift D₀ T₀ →
    LogJacobianBounds.IsDualDerivationFamily κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def RationalFinitePlacePrimeEquivalence : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = placeNorm (some (e w)) x

open Classical in
def RationalPlaceLogJacobianSumFormula : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', placeLogSum j u a b' = ∑ᶠ w, (Real.log (placeNorm w (j (b w))) -
    w.elim 0 fun q => if ∃ k, placeNorm w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def UltraproductExistenceOfHeights : Prop := DegreeEstimates → BoundedUltraproductExists
def BoundSubfieldOfHeightsAndValues : Prop := DegreeEstimates → PlaceResidueProperties → PolynomialBoundSubfield
def PointRealizationOfValues : Prop := PlaceResidueProperties → FiniteSetPointRealization
def RelationExclusionOfValues : Prop := PlaceResidueProperties → LowHeightRelationExclusion
def ArithmeticTransferStatement : Prop := LogJacobianBounds.DerivationBasisExtensionality → DerivationBasisExpansion ∧ DualDerivationEmbeddingCompatibility
def ScaledEmbeddingConstruction : Prop := DualDerivationsExist → PolynomialBoundSubfield → GeneratedFieldPresentation → DerivationBasisExpansion → ScaledEmbeddingsExist
def PlaceLogJacobianSumReduction : Prop := RationalFinitePlacePrimeEquivalence → RationalPlaceLogJacobianSumFormula
def ArithmeticCompatibilityReduction : Prop :=
  PlaceResidueProperties → FiniteSetPointRealization → LowHeightRelationExclusion → FiniteConstantFieldDescent → DualDerivationEmbeddingCompatibility → RationalPlaceLogJacobianSumFormula → JacobianDefectAsymptoticsStep

theorem assemble_arithmetic_foundations (dual : DualDerivationsExist) (ext : LogJacobianBounds.DerivationBasisExtensionality) (height : DegreeEstimates) (value : PlaceResidueProperties)
    (generated : GeneratedFieldPresentation) (constants : FiniteConstantFieldDescent) (primeDivisors : RationalFinitePlacePrimeEquivalence) (hInput42 : UltraproductExistenceOfHeights)
    (hFormula9 : BoundSubfieldOfHeightsAndValues) (points : PointRealizationOfValues) (relation : RelationExclusionOfValues) (bridge : ArithmeticTransferStatement)
    (reduction9 : ScaledEmbeddingConstruction) (sum : PlaceLogJacobianSumReduction) (gate : ArithmeticCompatibilityReduction) :
    BoundedUltraproductExists ∧ ScaledEmbeddingsExist ∧ JacobianDefectAsymptoticsStep :=
  ⟨hInput42 height, reduction9 dual (hFormula9 height value) generated (bridge ext).1,
    gate value (points value) (relation value) constants (bridge ext).2 (sum primeDivisors)⟩

end ArithmeticCore.V.AbcCriteria.Assumptions2
