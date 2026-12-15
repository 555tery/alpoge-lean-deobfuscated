/- Reading edition
Defines ultraproduct and specialization conditions for pointed families, algebraicity
criteria for point values, and local estimates used to compare logarithmic and canonical
heights.
-/

import P.Curves.W.WeightedCopyIngredientChain
import P.Curves.M.MarkedNodalFamiliesAndHeightInputs

noncomputable section
namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
open WeightedCopyFamily NodalFamily2 MeasureTheory

section
variable {X : Scheme.{0}} [IsIntegral X] {K L : Type} [Field K] [Field L] [Algebra K L]

def values6 (q : Spec (.of L) ⟶ X) : Set L := {w | ∃ f, HasValueAt q f w}

def IsUltraproductPoint (𝒰 : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] (ℓ : (∀ k, E k) →+* L)
    (p : ∀ k, Spec (.of (E k)) ⟶ X) (q : Spec (.of L) ⟶ X) : Prop :=
  (∀ U : X.Opens, pointImage q ∈ U ↔ ∀ᶠ k in 𝒰, pointImage (p k) ∈ U) ∧ ∀ f w, HasValueAt q f (ℓ w) ↔ ∀ᶠ k in 𝒰, HasValueAt (p k) f (w k)

def Specialises2 (q : Spec (.of L) ⟶ X) (W : ValuationSubring L) (p : Spec (.of K) ⟶ X) : Prop :=
  Over K W ∧ ∀ f a, HasValueAt p f a → ∃ w, HasValueAt q f w ∧ W.valuation (w - algebraMap K L a) < 1

def IsGenericLift (Φ : NodalFamily2) (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X) : Prop :=
  q ≫ Φ.π = spec (algebraMap K L) ≫ t ∧ adjoin K (values6 q) = ⊤ ∧ Algebra.Transcendental K L ∧ Φ.HasSmoothFiberAt (pointImage t)

structure PointedSpecializationSystem (Φ : PointedFamily2) {n : ℕ} (q : Spec (.of L) ⟶ Φ.X) (W : Fin (n + 1) → ValuationSubring L)
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) : Prop where
  generic2 : IsGenericLift Φ.toNodalFamily2 (p 0 ≫ Φ.π) q
  base : ∀ j, p j ≫ Φ.π = p 0 ≫ Φ.π
  injective : Function.Injective p
  transition3 : ∀ j, Specialises2 q (W j) (p j)
  mem : ∀ j : Fin n, pointImage (p j.succ) ∈ Set.range Φ.z

def MarkedPlanePresentation2 {n : ℕ} (W : Fin n → ValuationSubring L) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K)
    (a : Fin n → K) : Prop :=
  IsBoundedPlanePresentation N z G ∧ Transcendental K (z 0) ∧ ∀ j, z 0 ∉ W j ∨ (W j).valuation (z 0 - algebraMap K L (a j)) < 1

def IsExtendedAdmissibleScale (b : Set L) (m : ℕ) (s : L) (z : L × L × K) : Prop :=
  ScaledPowerBound b m s z ∨ z.1 ∈ b ∧ s * (z.1 / z.2.1) ^ m ∈ b ∧ s * (z.1 / z.2.1) ^ m / z.1 ∈ b

end

def ForAllPointUltraproducts (P : ∀ (Φ : NodalFamily2) (_ : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] {K : Type} [Field K],
    ((∀ k, E k) →+* K) → (∀ k, Spec (.of (E k)) ⟶ Φ.X) → Prop) : Prop := ∀ (Φ : NodalFamily2) (𝒰 : Ultrafilter ℕ)
  (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K] (e : (∀ k, E k) →+* K) p, IsUltraproductMap 𝒰 e → P Φ 𝒰 e p

def UltraproductPointExistence : Prop := ForAllPointUltraproducts fun _ 𝒰 _ _ _ _ e p => ∃ q, IsUltraproductPoint 𝒰 e p q

def UltraproductPointEventualEquality : Prop := ForAllPointUltraproducts fun _ 𝒰 _ _ _ _ e p => ∀ p' q, IsUltraproductPoint 𝒰 e p q → IsUltraproductPoint 𝒰 e p' q →
  ∀ᶠ k in 𝒰, p k = p' k

def UltraproductBaseCompatibility : Prop := ForAllPointUltraproducts fun Φ 𝒰 {E} _ {K} _ e p => ∀ (L : ℕ → Type) [∀ k, Field (L k)] (Ω : Type) [Field Ω]
  (ℓ : (∀ k, L k) →+* Ω) (σ : ∀ k, E k →+* L k) (ψ : K →+* Ω) q p' q', IsUltraproductMap 𝒰 ℓ →
  (∀ w, ψ (e w) = ℓ fun k => σ k (w k)) → (∀ k, q k ≫ Φ.π = spec (σ k) ≫ p k ≫ Φ.π) → IsUltraproductPoint 𝒰 e p p' →
    IsUltraproductPoint 𝒰 ℓ q q' → q' ≫ Φ.π = spec ψ ≫ p' ≫ Φ.π

def SpecEpiLifting : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] (ψ : L →+* Ω), Epi (spec ψ) ∧ ∀ (X : Scheme.{0}) [IsIntegral X]
  (q : Spec (.of Ω) ⟶ X), values6 q ⊆ Set.range ψ → ∃ q₀, spec ψ ≫ q₀ = q

def ChartEvaluationAndGeneration : Prop := ∀ (Φ : NodalFamily2) (P : Φ.AffineChartData) (K L : Type) [Field K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), q ≫ Φ.π = spec (algebraMap K L) ≫ t → pointImage q ∈ P.U →
    ∃ (t' : P.A →+* K) (ρ : P.B →+* L), (∀ g, HasSectionValueAt t (V := P.V) g (t' g)) ∧ (∀ a, HasValueAt q (P.ι a) (ρ a)) ∧
      ρ.comp (algebraMap _ _) = (algebraMap K L).comp t' ∧ adjoin K (Set.range ρ) = adjoin K (values6 q)

def MarkedSystemUltraproductExistence : Prop := ∀ (Φ : PointedFamily2) (χ : Φ.GaussianRayAgreement) (u : χ.B) (n N : ℕ) (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type)
  [∀ k, Field (E k)] [∀ k, CharZero (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K) (q : ∀ k, Spec (.of (L k)) ⟶ Φ.X) (W : ∀ k, Fin (n + 1) → ValuationSubring (L k))
  (p : ∀ k, Fin (n + 1) → (Spec (.of (E k)) ⟶ Φ.X)) (z : ∀ k, Fin 2 → L k) (G : ∀ k, MvPolynomial (Fin 2) (E k))
  (a : ∀ k, Fin (n + 1) → E k), IsUltraproductMap 𝒰 e → (∀ k, PointedSpecializationSystem Φ (q k) (W k) (p k) ∧
    MarkedPlanePresentation2 (W k) N (z k) (G k) (a k) ∧ pointImage (q k) ∈ Φ.X.basicOpen (U := χ.U) (χ.δ u)) →
      ∃ (L' : Type) (_ : Field L') (_ : Algebra K L') (q' : Spec (.of L') ⟶ Φ.X) (W' : _)
        (p' : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) (z' : _) (G' : MvPolynomial (Fin 2) K), PointedSpecializationSystem Φ q' W' p' ∧
        MarkedPlanePresentation2 W' N z' G' (fun j => e fun k => a k j) ∧ (∀ m, G'.coeff m = e fun k => (G k).coeff m) ∧
          IsUltraproductPoint 𝒰 e (fun k => p k 0) (p' 0)

def ForAllPointedSystems (P : ∀ (Φ : PointedFamily2) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L],
    (Spec (.of L) ⟶ Φ.X) → (Fin (n + 1) → ValuationSubring L) → (Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) → Prop) : Prop :=
  ∀ (Φ : PointedFamily2) (n : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)), PointedSpecializationSystem Φ q W p → P Φ q W p

def PointedSystemBaseChange : Prop := ForAllPointedSystems fun Φ _ {K L} _ _ _ q W p => ∀ (K' L' : Type) [Field K'] [Field L'] [Algebra K' L']
  (σ : K →+* K') (ψ : L →+* L') (W' : _ → ValuationSubring L'), ψ.comp (algebraMap K L) = (algebraMap K' L').comp σ →
  adjoin K' (Set.range ψ) = ⊤ → Algebra.Transcendental K' L' → (∀ j, Over K' (W' j) ∧ (W' j).comap ψ = W j) →
    PointedSpecializationSystem Φ (spec ψ ≫ q) W' fun j => spec σ ≫ p j

def UniversalSolutionRealization : Prop := ∀ (Φ : NodalFamily2) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), IsGenericLift Φ t q →
    ∃ (φ : Φ.RelativeHeightBounds K) (e : φ.C.field ≃ₐ[K] L), φ.t = t ∧ q = spec (e : φ.C.field →+* L) ≫ φ.q

def SmoothFiberSpecializationLaws : Prop := ForAllSmoothFibers fun {Φ E} _ _ φ => IsGenericLift Φ φ.t φ.q ∧
  (Function.Injective fun x : φ.C.RationalPoint2 => x.1 ≫ φ.i) ∧ (∀ p : Spec (.of E) ⟶ Φ.X, p ≫ Φ.π = φ.t ↔ ∃ x : φ.C.RationalPoint2,
    x.1 ≫ φ.i = p) ∧ ∀ (x : φ.C.RationalPoint2) W, Specialises2 φ.q W (x.1 ≫ φ.i) ↔ W.toSubring = localRing2 x.centre2

def FieldIsoExtends : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurveData F) (e : C'.field ≃ₐ[F] C.field), ∃ f : C.X ≅ C'.X,
  f.hom ≫ C'.hom = C.hom ∧ ∀ (x : C.RationalPoint2) (x' : C'.RationalPoint2),
    (∀ g, e g ∈ localRing2 x.centre2 ↔ g ∈ localRing2 x'.centre2) → x.1 ≫ f.hom = x'.1

def FixedValuationPointFiniteness : Prop := ForAllPointedSystems fun Φ {n K _} _ _ _ _ W _ => Φ.FiniteModuli2 n →
  {x : Spec (.of K) ⟶ Φ.X | ∃ q p, PointedSpecializationSystem Φ q W p ∧ p 0 = x}.Finite

def InfiniteTranscendentalOrbit : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : Subfield K) (α : K),
  Transcendental k α → ∃ σ : ℕ → K ≃+* K, (Function.Injective fun i => σ i α) ∧ ∀ i, ∀ a ∈ k, σ i a = a

def InfiniteConjugates : Prop := ∀ (K L : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field L] [Algebra K L]
  (k : Subfield K) (α : K) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K), Transcendental k α → IsBoundedPlanePresentation N z G →
  Transcendental K (z 0) → (∀ m, G.coeff m ∈ k) → ∃ (σ : ℕ → K ≃+* K) (ψ : ℕ → L ≃+* L),
    (Function.Injective fun i => σ i α) ∧ ∀ i, (∀ a ∈ k, σ i a = a) ∧ ψ i (z 0) = z 0 ∧
      ∀ a, ψ i (algebraMap K L a) = algebraMap K L (σ i a)

def PointValuesAlgebraicOverModel (Φ : PointedFamily2) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : Fin (n + 1) → ValuationSubring L) (x : Spec (.of K) ⟶ Φ.X) : Prop := Φ.FiniteModuli2 n → ∀ (k : Subfield K) N z
  (G : MvPolynomial (Fin 2) K) a, MarkedPlanePresentation2 W N z G a → (∀ m, G.coeff m ∈ k) → (∀ j, a j ∈ k) →
    ∀ α ∈ values6 x, IsAlgebraic k α

def ClosedFieldPointAlgebraicity : Prop := ForAllPointedSystems fun Φ _ {K _} _ _ _ _ W p => IsAlgClosed K → PointValuesAlgebraicOverModel Φ W (p 0)

def PointAlgebraicity : Prop := ForAllPointedSystems fun Φ _ _ _ _ _ _ _ W p => PointValuesAlgebraicOverModel Φ W (p 0)

def PointHeightBoundOnOpen (Φ : PointedFamily2) (U : Φ.X.Opens) : Prop := ∀ (n N : ℕ) (f : Φ.K), Φ.FiniteModuli2 n → ∃ c : ℕ,
  ∀ (E L : Type) [Field E] [NumberField E] [Field L] [Algebra E L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of E) ⟶ Φ.X)) z (G : MvPolynomial (Fin 2) E) a α, PointedSpecializationSystem Φ q W p →
    MarkedPlanePresentation2 W N z G a → pointImage q ∈ U → HasValueAt (p 0) f α →
      logHeight₁ α ≤ c * (coefficientHeightSum3 G + ∑ j, logHeight₁ (a j) + finrank ℚ E)

def BasicOpenPointHeightBound : Prop := ∀ (Φ : PointedFamily2) (χ : Φ.GaussianRayAgreement) (u : χ.B), PointHeightBoundOnOpen Φ (Φ.X.basicOpen (U := χ.U) (χ.δ u))

def GlobalPointHeightBound : Prop := ∀ Φ : PointedFamily2, PointHeightBoundOnOpen Φ ⊤

def ForAllMarkedPoints (Φ : PointedFamily2) (n N : ℕ) (P : ∀ {E : Type} [Field E] [NumberField E] (φ : Φ.RelativeHeightBounds E), φ.C.RationalPoint2 → ℝ →
    Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.RelativeHeightBounds E) (x : φ.C.RationalPoint2) (y : Fin n → φ.C.RationalPoint2) H,
  Function.Injective y → φ.i x.centre2 ∉ Set.range Φ.z → (∀ j, φ.i (y j).centre2 ∈ Set.range Φ.z) → 0 ≤ H →
    BoundedMarkedPlaneModel (insert x (Set.range y)) N H → P φ x H

def CurveReductionHeightExists : Prop := ∀ (Φ : PointedFamily2) (n N : ℕ) (f : Φ.K), Φ.FiniteModuli2 n → ∃ c : ℕ,
  ForAllMarkedPoints Φ n N fun {E} _ _ φ x H => ∀ α, HasValueAt (x.1 ≫ φ.i) f α → logHeight₁ α ≤ c * (H + finrank ℚ E)

def DerivationNonvanishing : Prop := ForAllDerivations fun {A B} _ _ _ δ => IsDualising2 δ → ∀ (p : Ideal B) [p.IsPrime], ∀ a ∈ p,
  Algebra.FormallyUnramified A (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a}) → δ a ∉ p

def MarkedDivisorTransitionLaws : Prop := ∀ Φ : PointedFamily2, HasLocallyUnitRatios Φ.f ∧ HasLocallyUnitRatios Φ.chartRatio ∧
  ∀ y, Φ.f y ∈ localRing2 y ∧ (IsUnitAt2 y (Φ.f y) ↔ y ∉ Set.range Φ.z)

def MarkedGeneratorDerivativeUnit : Prop := ∀ (Φ : PointedFamily2) (χ : Φ.GaussianRayAgreement) (a : χ.B), ∀ y ∈ χ.U, y ∈ Set.range Φ.z →
  IsUnitAt2 y (χ.ι a / Φ.f y) → IsUnitAt2 y (χ.ι (χ.δ a))

def AffineUnitCover : Prop := ∀ Φ : PointedFamily2, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.SmoothChartsGiveLogCharts) (a : ∀ j, (P j).B),
  ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ U j ≤ (P j).U ∧ (∀ z ∈ U j, IsUnitAt2 z ((P j).ι (a j) / Φ.f z)) ∧
    ((∀ z ∈ U j, IsUnitAt2 z ((P j).ι (a j))) ∨ ∀ z ∈ U j, IsUnitAt2 z ((P j).ι ((P j).δ (a j))))

def CompactPowerClearing : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (c f : X → X.functionField) s g,
  IsCompact (U : Set X) → HasLocallyUnitRatios c → HasLocallyUnitRatios f →
  (∀ z ∈ U, s / c z ∈ localRing2 z ∧ (IsUnitAt2 z (s / c z) → g / f z ∈ localRing2 z)) →
    ∃ N > 0, ∀ z ∈ U, (s / c z) ^ N * (g / f z) ∈ localRing2 z

def AmpleSectionCover : Prop := ∀ (Φ : NodalFamily2) (c f : Φ.X → Φ.K) (O : Φ.X → Φ.X.Opens), HasLocallyUnitRatios c → HasLocallyUnitRatios f →
  IsAmple2 Φ.π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (y : Fin ν → Φ.X) (W : Fin ν → Φ.X.Opens) (V : Fin ν → Φ.T.Opens)
    (η : Fin ν → Φ.K), ⨆ i, W i = ⊤ ∧ ∀ i, W i ≤ O (y i) ∧ W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧
      (∀ z ∈ W i, IsUnitAt2 z (η i / c z ^ m) ∧ IsUnitAt2 z (f (y i) / f z)) ∧
        ∀ z, Φ.π z ∈ V i → η i / c z ^ m ∈ localRing2 z ∧ η i / c z ^ m * (f (y i) / f z) ∈ localRing2 z

def EmbeddingMassProductBound2 : Prop := ∀ (m M N : ℕ) (δ : ℝ), 0 < m → 0 < δ → ∃ c ≥ (1 : ℝ), ForAllNumberFieldFunctionFields fun F K _ _ _ _ =>
  ∀ (σ : F →+* ℂ) (τ s : K) (H : ℝ) (Z : Finset (K × K × F)), Transcendental F τ → Z.card ≤ M →
    (∀ z ∈ Z, IsGapSet τ M H z) → (∀ χ : embeddingsOver K σ, ∃ z ∈ Z, IsExtendedAdmissibleScale {x | ‖χ.1 x‖ ≤ N} m s z) →
      embeddingMass σ m s τ ≤ ENNReal.ofReal (c * ∏ z ∈ Z, (max 1 ‖σ z.2.2‖⁻¹) ^ δ)

def PlaceSumDenominatorBound : Prop := ∀ (E : Type) [Field E] [NumberField E] (R : Finset E) (α e : InfinitePlace E → E)
  (α' e' : FinitePlace E → E), 0 ∉ R → (∀ v, α v ≠ 0 ∧ e v ∈ R) → (∀ v, α' v ≠ 0 ∧ e' v ∈ R) → (Set.range α').Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v / e v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v / e' v)) ≤
      ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) +
        ∑ x ∈ R, logHeight₁ x

def HeightComparisonData {E : Type} [Field E] [NumberField E] {C : SmoothCurveData E} (x : C.RationalPoint2) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field × E)) (R : Finset E), IsParameter2 x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, PluriformTangentCondition x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, IsGapSet τ M H z) ∧ 0 ∉ R ∧ ∑ e ∈ R, logHeight₁ e ≤ H ∧
    ∀ β : ℕ+ → Set E, IsHomogeneousGauge β → ∃ y ∈ Y, (∃ e ∈ R, ∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * (y.2 / e) ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, IsHomogeneousGauge β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, IsExtendedAdmissibleScale (β' N) m y.1 z

def HeightDifferenceBound2 : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurveData E) (x : C.RationalPoint2) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 →
  HeightComparisonData x T a b m k M N H → CanonicalLe2 x T m h →
    m * (logHeight a - logHeight b) ≤ k * h + (k + 1) * H + c * finrank ℚ E

def LocalAdmissibleScaleBound (Φ : NodalFamily2) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) {V : Φ.T.Opens} (g : Set Γ(Φ.T, V)) (m : ℕ) :
    Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.RelativeHeightBounds E) (τ κ : φ.C.field) (H : ℝ), 0 ≤ H →
    φ.IsDualisingForm (κ • D E _ τ) → (∀ a ∈ g, ∀ γ, HasSectionValueAt φ.t a γ → logHeight₁ γ ≤ H) →
      ∃ Z : Finset (φ.C.field × φ.C.field × E), Z.card ≤ M ∧ (∀ z ∈ Z, IsGapSet τ M H z) ∧ ∀ β (η : Φ.K) η', IsHomogeneousGauge β →
        HasValuesInOnOpen φ.q (β N) U (S η) → HasValueAt φ.q (η / Φ.c (pointImage φ.q) ^ m) η' →
          ∃ z ∈ Z, IsExtendedAdmissibleScale (β (N * N')) m (η' * κ ^ m) z

def RegularChartScaleBound : Prop := ∀ (Φ : NodalFamily2) (P : Φ.SmoothChartsGiveLogCharts) (U : Φ.X.Opens) (m : ℕ), U ≤ P.U →
  LocalAdmissibleScaleBound Φ U (fun η => insert (η / P.e ^ m) P.regularFunctionSpan) (V := P.V) P.g m

def DerivativeUnitScaleBound : Prop := ∀ (Φ : NodalFamily2) (P : Φ.SmoothChartsGiveLogCharts) (U : Φ.X.Opens) (a : P.B) (m : ℕ), 0 < m → U ≤ P.U →
  (∀ z ∈ U, IsUnitAt2 z (P.ι (P.δ a))) →
    LocalAdmissibleScaleBound Φ U (fun η => {P.ι a, η * P.ι a ^ (m - 1) / (P.e * P.ι (P.δ a)) ^ m}) (V := P.V) P.g m

def coverExistence : Prop := ∀ Φ : PointedFamily2, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.SmoothChartsGiveLogCharts), ⨆ j, U j = ⊤ ∧
  ∀ j, IsAffineOpen (U j) ∧ ∀ m > 0, ∃ S, LocalAdmissibleScaleBound Φ.toNodalFamily2 (U j) S (V := (P j).V) (P j).g m ∧
    ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / (Φ.chartRatio z ^ m * Φ.f z) ∈ localRing2 z → S η ⊆ localRing2 z

def MarkedHeightComparisonDataExistence : Prop := ∀ (Φ : PointedFamily2) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n N₀ : ℕ),
  IsAmple2 Φ.π Φ.chartRatio → Φ.FiniteModuli2 n → IsPresentation2 Φ.chartRatio s r k → ∃ c : ℕ, ∀ m₀, ∃ m > m₀, ∃ (M : ℕ) (N : ℕ+),
    ForAllMarkedPoints Φ n N₀ fun {E} _ _ φ x H => ∀ a b, IsImage2 (x.1 ≫ φ.i) s a → IsImage2 (x.1 ≫ φ.i) r b →
      HeightComparisonData x (φ.i ⁻¹' Set.range Φ.z) a b m k M N (c * (H + finrank ℚ E))

end ArithmeticCore.SmoothCurveData.MainAssembly
