/- Reading edition
Defines local evaluation, smooth fibers, differential charts and uniform section estimates
for comparing projective heights with canonical heights in nodal families.
-/

import P.Curves.J.JacobianDerivationsUltraproductsAndHeights

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
namespace WeightedCopyFamily

section
variable {X T : Scheme.{0}} {L : Type} [Field L]

abbrev pointImage (p : Spec (.of L) ⟶ X) : X := p (IsLocalRing.closedPoint L)

def HasSectionValueAt (t : Spec (.of L) ⟶ T) {V : T.Opens} (g : Γ(T, V)) (z : L) : Prop :=
  ∃ h : pointImage t ∈ V, Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) = z

variable [IsIntegral X]

def genericFieldPoint (X : Scheme.{0}) [IsIntegral X] : Spec (.of X.functionField) ⟶ X := X.fromSpecStalk (genericPoint X)

def IsRegularOn2 (U : X.Opens) (f : X.functionField) : Prop := ∀ z ∈ U, f ∈ localRing2 z

def IsGenericPullback (π : X ⟶ T) {V : T.Opens} (g : Γ(T, V)) (f : X.functionField) : Prop :=
  ∃ h : genericPoint X ∈ π ⁻¹ᵁ V, X.presheaf.germ _ _ h (π.app V g) = f

def HasValuesInOnOpen (p : Spec (.of L) ⟶ X) (b : Set L) (U : X.Opens) (S : Set X.functionField) : Prop :=
  pointImage p ∈ U ∧ ∀ f ∈ S, ∃ z ∈ b, HasValueAt p f z

end

def LocalRingProperties : Prop := ∀ (X : Scheme.{0}) [IsIntegral X], (∀ f : X.functionField, IsOpen {z | f ∈ localRing2 z} ∧
  IsOpen {z | IsUnitAt2 z f} ∧ ∀ z, f ∈ localRing2 z → (IsUnitAt2 z f ↔ ¬ VanishesAt2 z f)) ∧
  (∀ y z : X, z ⤳ y → localRing2 y ≤ localRing2 z) ∧ ∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)), ∀ z ∈ U,
    X.presheaf.germ U _ h a ∈ localRing2 z ∧ (IsUnitAt2 z (X.presheaf.germ U _ h a) ↔ z ∈ X.basicOpen a)

def PointEvaluationProperties : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (p : Spec (.of L) ⟶ X),
  (∃ φ : localRing2 (pointImage p) →+* L, (∀ f z, HasValueAt p f z ↔ ∃ h, φ ⟨f, h⟩ = z) ∧ ∀ f, φ f ≠ 0 ↔ IsUnitAt2 (pointImage p) f.1) ∧
  (∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)) z, pointImage p ∈ U →
    (HasValueAt p (X.presheaf.germ U _ h a) z ↔ HasSectionValueAt p a z)) ∧ ∀ (L' : Type) [Field L'] (σ : L →+* L'),
      pointImage (spec σ ≫ p) = pointImage p ∧ ∀ f z', HasValueAt (spec σ ≫ p) f z' ↔ ∃ z, HasValueAt p f z ∧ σ z = z'

def SectionEvaluationProperties : Prop := ∀ (T : Scheme.{0}) (V : T.Opens) (L : Type) [Field L], (∀ t : Spec (.of L) ⟶ T,
  (pointImage t ∈ V → ∃ φ : Γ(T, V) →+* L, ∀ g, (∀ z, HasSectionValueAt t g z ↔ φ g = z) ∧ (φ g ≠ 0 ↔ pointImage t ∈ T.basicOpen g)) ∧
  (∀ (L' : Type) [Field L'] (σ : L →+* L') (g : Γ(T, V)) z, HasSectionValueAt t g z → HasSectionValueAt (spec σ ≫ t) g (σ z)) ∧
    ∀ (T' : Scheme.{0}) (π : T ⟶ T') (V' : T'.Opens) (h : V ≤ π ⁻¹ᵁ V') (g : Γ(T', V')) z, pointImage t ∈ V →
      (HasSectionValueAt t (π.appLE V' V h g) z ↔ HasSectionValueAt (t ≫ π) g z)) ∧
  (IsAffineOpen V → ∀ φ : Γ(T, V) →+* L, ∃! t : Spec (.of L) ⟶ T, ∀ g, HasSectionValueAt t g (φ g))

def UltrafilterPointExistence : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] [CompactSpace X] (𝒰 : Ultrafilter ℕ) (L : ℕ → Type)
  [∀ k, Field (L k)] (Ω : Type) [Field Ω] (ℓ : (∀ k, L k) →+* Ω) (p : ∀ k, Spec (.of (L k)) ⟶ X), IsUltraproductMap 𝒰 ℓ →
    ∃ q : Spec (.of Ω) ⟶ X, (∀ U : X.Opens, pointImage q ∈ U → ∀ᶠ k in 𝒰, pointImage (p k) ∈ U) ∧
      ∀ f z, HasValueAt q f z → ∃ w, ℓ w = z ∧ ∀ᶠ k in 𝒰, HasValueAt (p k) f (w k)

def ValuationSpecializationProperties : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (L : Type) [Field L]
  (p : Spec (.of L) ⟶ X) (O : ValuationSubring L), (∀ n : ℕ, (n : L)⁻¹ ∈ O) →
    ∃ y, pointImage p ⤳ y ∧ ∀ f ∈ localRing2 y, ∃ z ∈ O, HasValueAt p f z

def UniformProperCoverBounds : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (ι : Type) [Finite ι]
  (U : ι → X.Opens) (S : ι → Set X.functionField), ⨆ i, U i = ⊤ → (∀ i, (S i).Finite ∧ ∀ f ∈ S i, IsRegularOn2 (U i) f) →
    ∃ N, ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ X) (β : ℕ+ → Set L), IsHomogeneousGauge β → ∃ i, HasValuesInOnOpen p (β N) (U i) (S i)

def RegularOnInfPullbackDecomposition : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] (π : X ⟶ T) (b : T ⟶ Spec (.of ℚ)) [IsSeparated b]
  (U : X.Opens) (V : T.Opens) (f : X.functionField), IsAffineOpen U → IsAffineOpen V → genericPoint X ∈ U ⊓ π ⁻¹ᵁ V →
  IsRegularOn2 (U ⊓ π ⁻¹ᵁ V) f → ∃ (n : ℕ) (a g' : Fin n → X.functionField) (g : Fin n → Γ(T, V)),
    (∀ j, IsRegularOn2 U (a j) ∧ IsGenericPullback π (g j) (g' j)) ∧ f = ∑ j, a j * g' j

def UniformFiberCoverBounds : Prop := ∀ (Φ : NodalFamily2) (ι κ : Type) [Finite ι] [Finite κ] (W : ι → Φ.X.Opens) (V : ι → Φ.T.Opens)
  (U : κ → Φ.X.Opens) (S : ι → Set Φ.X.functionField) (S' : ι → κ → Set Φ.X.functionField), ⨆ i, W i = ⊤ → ⨆ j,
    U j = ⊤ →
  (∀ i, W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧ (S i).Finite ∧ ∀ f ∈ S i, IsRegularOn2 (W i) f) →
  (∀ i j, IsAffineOpen (U j) ∧ (S' i j).Finite ∧ ∀ f ∈ S' i j, IsRegularOn2 (U j ⊓ Φ.π ⁻¹ᵁ V i) f) →
    ∃ N, ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ Φ.X) (β : ℕ+ → Set E), IsHomogeneousGauge β → ∃ i, HasValuesInOnOpen p (β N) (W i)
      (S i) ∧
      ∀ (L : Type) [Field L] (σ : E →+* L) (q : Spec (.of L) ⟶ Φ.X) (β' : ℕ+ → Set L), IsHomogeneousGauge β' →
        (∀ M, Set.MapsTo σ (β M) (β' M)) → q ≫ Φ.π = spec σ ≫ p ≫ Φ.π → ∃ j, HasValuesInOnOpen q (β' N) (U j) (S' i j)

def RestrictionProperty : Prop := ∀ (Y X : Scheme.{0}) [IsIntegral Y] [IsIntegral X] (i : Y ⟶ X),
  pointImage (genericFieldPoint Y ≫ i) = i (genericPoint Y) ∧ ∀ z : Y, ∀ f ∈ localRing2 (i z), ∃ f', HasValueAt (genericFieldPoint Y ≫ i) f f' ∧
    f' ∈ localRing2 z ∧ (IsUnitAt2 z f' ↔ IsUnitAt2 (i z) f) ∧
      ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ Y) a, pointImage p = z → (HasValueAt (p ≫ i) f a ↔ HasValueAt p f' a)

def CurvePointEvaluationProperties : Prop := ∀ (F : Type) [Field F] (C : SmoothCurveData F),
    genericFieldPoint C.X ≫ C.hom = spec (algebraMap F C.field) ∧
  (∀ a z, algebraMap F C.field a ∈ localRing2 z) ∧
    ∀ (x : C.RationalPoint2) f a, HasValueAt x.1 f a ↔ VanishesAt2 x.centre2 (f - algebraMap F _ a)

def AffineRegularFunctionsDedekind : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurveData F) (U : C.X.Opens)
  (B : Subalgebra F C.field), IsAffineOpen U → (B : Set C.field) = regularFunctions U → IsAffineDedekindModel B

def ParameterDifferentialProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (x : C.RationalPoint2) τ,
    IsParameter2 x τ →
  Transcendental F τ ∧ τ ∈ localRing2 x.centre2 ∧ ∀ f ∈ localRing2 x.centre2, ∃ e ∈ localRing2 x.centre2,
    D F _ f = e • D F _ τ

def SmoothConnectedGeometricallyIntegral : Prop := ∀ (X T : Scheme.{0}) (π : X ⟶ T) [SmoothOfRelativeDimension 1 π]
    [GeometricallyConnected π],
  GeometricallyIntegral π

def PlanePresentationBaseChange : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (C : SmoothCurveData F) (C' : SmoothCurveData E) (p : C'.X ⟶ C.X) (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
  IsBaseChange2 p → IsBoundedPlanePresentation n z G → ∃ (z' : Fin 2 → C'.field) (G' : MvPolynomial (Fin 2) E),
    IsBoundedPlanePresentation n z' G' ∧ coefficientHeightSum3 G' = finrank F E * coefficientHeightSum3 G

def InfiniteDepthScaling : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurveData E) (x : C.RationalPoint2) T (m N : ℕ) (h : ℝ) τ
  (s : InfinitePlace E → C.field) (α : InfinitePlace E → E) (s' : FinitePlace E → C.field) (α' : FinitePlace E → E)
  (A : InfinitePlace E → ℝ), 0 < m → 0 < N → CanonicalLe2 x T m h → IsParameter2 x τ → (Set.range α').Finite →
  (∀ v, PluriformTangentCondition x T m τ (s v) (α v) ∧ 1 ≤ A v ∧
    ∀ σ, InfinitePlace.mk σ = v → embeddingMass σ m (s v) τ ≤ ENNReal.ofReal (A v)) →
  (∀ v, PluriformTangentCondition x T m τ (s' v) (α' v) ∧ IsLogarithmic2 (((N : C.field) * s' v) • power2 E m (D E _ τ)) v.1) →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) ≤
      h + m * ∑ v : InfinitePlace E, v.mult * Real.log (2 * A v) + finrank ℚ E * Real.log N

def HasBoundedSectionData {E : Type} [Field E] [NumberField E] {C : SmoothCurveData E} (x : C.RationalPoint2) {n n' : ℕ} (a : Fin n → E)
    (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E) (Y : Set (C.field × E))
  (Z : Finset (C.field × C.field × E)), IsParameter2 x τ ∧ l ≠ 0 ∧ Y.Finite ∧ (∀ y ∈ Y, PluriformTangentCondition x ∅ m τ y.1 y.2) ∧
    Z.card ≤ M ∧ (∀ z ∈ Z, IsGapSet τ M H z) ∧ ∀ β : ℕ+ → Set E, IsHomogeneousGauge β → ∃ y ∈ Y,
      (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧ ∀ β' : ℕ+ → Set C.field, IsHomogeneousGauge β' →
        (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) → ∃ z ∈ Z, ScaledPowerBound (β' N) m y.1 z

def HeightBoundOfSectionData : Prop := ∀ (m k M : ℕ) (N : ℕ+) (δ : ℝ), 0 < m → 0 < δ → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurveData E) (x : C.RationalPoint2) (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 → 0 ≤ H →
  HasBoundedSectionData x a b m k M N H → CanonicalLe2 x ∅ m h → m * (logHeight a - logHeight b) ≤ k * h + δ * H + c * finrank ℚ E

def IsLocalDifferentialGenerator {F : Type} [Field F] (C : SmoothCurveData F) (t : C.field) (c : C.X →
    C.field) : Prop := Transcendental F t ∧
  ∀ y, c y ≠ 0 ∧ ∀ s : C.field, s • D F _ t ∈ formsOn2 F (localRing2 y : Set C.field) ↔ s / c y ∈ localRing2 y

def PositiveGenusCanonicalSemiample : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) t c, IsLocalDifferentialGenerator C t c →
  0 < C.genus2 → ∀ y, ∃ m > 0, ∃ s, (∀ z, s / c z ^ m ∈ localRing2 z) ∧ IsUnitAt2 y (s / c y ^ m)

def CanonicalChartExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F), ∃ t c, IsLocalDifferentialGenerator C t c ∧
  D (Base C.hom) C.field t ≠ 0 ∧
    ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart2 C.hom U (e • D (Base C.hom) C.field t) ∧ ∀ z ∈ U, IsUnitAt2 z (e / c z)

end WeightedCopyFamily

namespace NodalFamily2
open WeightedCopyFamily
variable (Φ : NodalFamily2)

abbrev K : Type := Φ.X.functionField

def WittWeightAtLeast (c f e : Φ.K) : Prop := D (Base Φ.π) Φ.K f = (e * c) • Φ.θ

def IsSmoothAt2 (z : Φ.X) : Prop := ∃ f ∈ localRing2 z, ∃ e, Φ.WittWeightAtLeast (Φ.c z) f e ∧ IsUnitAt2 z e

def HasSmoothFiberAt (τ : Φ.T) : Prop := ∀ z, Φ.π z = τ → Φ.IsSmoothAt2 z

structure AffineChartData where
  U : Φ.X.Opens
  V : Φ.T.Opens
  le : U ≤ Φ.π ⁻¹ᵁ V
  mem : genericPoint Φ.X ∈ U
  affine : IsAffineOpen U
  affineV : IsAffineOpen V

def AffineChartData.A {Φ : NodalFamily2} (P : Φ.AffineChartData) : Type := Γ(Φ.T, P.V)

def AffineChartData.B {Φ : NodalFamily2} (P : Φ.AffineChartData) : Type := Γ(Φ.X, P.U)

instance (P : Φ.AffineChartData) : CommRing P.A := inferInstanceAs (CommRing Γ(Φ.T, P.V))
instance (P : Φ.AffineChartData) : CommRing P.B := inferInstanceAs (CommRing Γ(Φ.X, P.U))
instance (P : Φ.AffineChartData) : Algebra P.A P.B := (Φ.π.appLE P.V P.U P.le).hom.toAlgebra

def AffineChartData.ι {Φ : NodalFamily2} (P : Φ.AffineChartData) : P.B →+* Φ.K := (Φ.X.presheaf.germ P.U _ P.mem).hom

structure GaussianRayAgreement extends Φ.AffineChartData where
  e : Φ.K
  δ : Derivation toAffineChartData.A toAffineChartData.B toAffineChartData.B
  dualising : IsDualising2 δ
  nodal : IsNodal2 δ
  slope : ∀ a, Φ.WittWeightAtLeast e (toAffineChartData.ι a) (toAffineChartData.ι (δ a))
  unit : ∀ z ∈ U, IsUnitAt2 z (e / Φ.c z)

theorem exists_chart_containing (y : Φ.X) : ∃ χ : Φ.GaussianRayAgreement, y ∈ χ.U := by
  obtain ⟨U, e, mem, ⟨V, h, g, a, a', δ, d, n, s⟩, u⟩ := Φ.chart2 y
  exact ⟨⟨⟨U, V, h, g, a, a'⟩, e, δ, d, n, fun a => (s a).trans (mul_smul _ _ _).symm, u⟩, mem⟩

structure SmoothChartsGiveLogCharts extends Φ.GaussianRayAgreement where
  n : ℕ
  u : Fin n → toAffineChartData.B
  γ : Fin n → Fin n → toAffineChartData.B
  g : Set toAffineChartData.A
  h : toAffineChartData.A → Fin n → toAffineChartData.B
  finite : g.Finite
  eq : ∀ l, u l = ∑ l', γ l l' * δ (u l')
  eq' : ∀ a ∈ g, algebraMap _ _ a = ∑ l, h a l * δ (u l)
  smooth : ∀ τ ∈ V, Φ.HasSmoothFiberAt τ ↔ ∃ a ∈ g, τ ∈ Φ.T.basicOpen (U := V) a

def SmoothChartsGiveLogCharts.regularFunctionSpan {Φ : NodalFamily2} (P : Φ.SmoothChartsGiveLogCharts) : Set Φ.K :=
  P.ι '' (Set.range P.u ∪ Set.range (Function.uncurry P.γ) ∪ Set.image2 P.h P.g Set.univ)

structure RelativeHeightBounds (E : Type) [Field E] : Type 1 where
  C : SmoothCurveData E
  t : Spec (.of E) ⟶ Φ.T
  i : C.X ⟶ Φ.X
  isPullback : IsPullback i C.hom Φ.π t

variable {Φ} {E : Type} [Field E] (φ : Φ.RelativeHeightBounds E)

abbrev RelativeHeightBounds.q : Spec (.of φ.C.field) ⟶ Φ.X := genericFieldPoint φ.C.X ≫ φ.i

def RelativeHeightBounds.IsCompatible8 (P : Φ.AffineChartData) (t : P.A →+* E) (ρ : P.B →+* φ.C.field) : Prop :=
  pointImage φ.q ∈ P.U ∧ (∀ g, HasSectionValueAt φ.t (V := P.V) g (t g)) ∧ ∀ a, HasValueAt φ.q (P.ι a) (ρ a)

def RelativeHeightBounds.IsDualisingForm (ϑ : Ω[φ.C.field⁄E]) : Prop := ϑ ≠ 0 ∧ ∀ f e f' e', Φ.WittWeightAtLeast (Φ.c (pointImage φ.q)) f e → HasValueAt φ.q f f' →
  HasValueAt φ.q e e' → D E φ.C.field f' = e' • ϑ

end NodalFamily2

namespace WeightedCopyFamily
open NodalFamily2

def NodalLocalWeightProperties : Prop := ∀ (Φ : NodalFamily2) (y : Φ.X), Φ.c y ≠ 0 ∧ (∀ᶠ z in nhds y, IsUnitAt2 z (Φ.c y / Φ.c z)) ∧
  (∀ z, z ⤳ y → IsUnitAt2 z (Φ.c y / Φ.c z)) ∧ ∀ f ∈ localRing2 y, ∃ e ∈ localRing2 y, Φ.WittWeightAtLeast (Φ.c y) f e

def SmoothLocusProperties : Prop := ∀ Φ : NodalFamily2, IsOpen {z | Φ.IsSmoothAt2 z} ∧ IsOpen {τ | Φ.HasSmoothFiberAt τ} ∧
  ∀ χ : Φ.GaussianRayAgreement, ∀ z ∈ χ.U, Φ.IsSmoothAt2 z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a)

def FiniteChartCover : Prop := ∀ Φ : NodalFamily2, ∃ (n : ℕ) (P : Fin n → Φ.SmoothChartsGiveLogCharts), ⨆ j, (P j).U = ⊤

def ForAllSmoothFibers (P : ∀ {Φ : NodalFamily2} {E : Type} [Field E] [CharZero E], Φ.RelativeHeightBounds E → Prop) : Prop :=
  ∀ (Φ : NodalFamily2) (E : Type) [Field E] [CharZero E] (φ : Φ.RelativeHeightBounds E), P φ

def AffineFiberEvaluationProperties : Prop := ForAllSmoothFibers fun {Φ E} _ _ φ => ∀ P : Φ.AffineChartData, (pointImage φ.q ∈ P.U → ∃ t ρ, φ.IsCompatible8 P t ρ) ∧
  ∀ t ρ, φ.IsCompatible8 P t ρ → IsGeneratingFiberMap t ρ ∧ IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = regularFunctions (φ.i ⁻¹ᵁ P.U) ∧ ∀ (R : Type) [CommRing R] [Algebra E R]
      (ν : P.B →+* R), ν.comp (algebraMap _ _) = (algebraMap E R).comp t →
        ∃ μ : Algebra.adjoin E (Set.range ρ) →ₐ[E] R, ∀ a, μ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ = ν a

def SmoothFiberLocusMembership : Prop := ForAllSmoothFibers fun {Φ _} _ _ φ => (∀ z, Φ.IsSmoothAt2 (φ.i z)) ∧ Φ.HasSmoothFiberAt (pointImage φ.t)

def ExistsFormOnSmoothFibers : Prop := ForAllSmoothFibers fun φ => ∃ ϑ, φ.IsDualisingForm ϑ

def LocalDifferentialGeneration : Prop := ForAllSmoothFibers fun {Φ E} _ _ φ => ∀ ϑ, φ.IsDualisingForm ϑ → ∀ z : φ.C.X, ∃ κ ≠ 0,
  HasValueAt φ.q (Φ.c (φ.i z) / Φ.c (pointImage φ.q)) κ ∧ (∀ f ∈ localRing2 z, ∃ e ∈ localRing2 z, D E φ.C.field f = (e * κ) • ϑ) ∧
    ∃ f ∈ localRing2 z, ∃ e, IsUnitAt2 z e ∧ D E φ.C.field f = (e * κ) • ϑ

def FiberSectionSpecialization : Prop := ∀ (Φ : NodalFamily2) (E : Type) [Field E] [NumberField E] (φ : Φ.RelativeHeightBounds E) (x : φ.C.RationalPoint2),
  ∃ (τ κ : φ.C.field) (l : E), IsParameter2 x τ ∧ l ≠ 0 ∧ φ.IsDualisingForm (κ • D E _ τ) ∧ ∀ T (m : ℕ) (η : Φ.K) η' α,
    (∀ z ∉ T, η / Φ.c (φ.i z) ^ m ∈ localRing2 (φ.i z)) → HasValueAt φ.q (η / Φ.c (pointImage φ.q) ^ m) η' →
    HasValueAt (x.1 ≫ φ.i) (η / Φ.c (pointImage (x.1 ≫ φ.i)) ^ m) α → α ≠ 0 → PluriformTangentCondition x T m τ (η' * κ ^ m) (α * l ^ m)

def SmoothRestrictionOfSmoothFibers : Prop := ∀ (Φ : NodalFamily2) (V : Φ.T.Opens), (∀ τ ∈ V, Φ.HasSmoothFiberAt τ) →
  SmoothOfRelativeDimension 1 (Φ.π ∣_ V)

def SmoothFiberExistence : Prop := ∀ (Φ : NodalFamily2) (E : Type) [Field E] (t : Spec (.of E) ⟶ Φ.T), Φ.HasSmoothFiberAt (pointImage t) →
  ∃ φ : Φ.RelativeHeightBounds E, φ.t = t

def FiberFunctionFieldUniqueness : Prop := ForAllSmoothFibers fun {Φ E} _ _ φ => ∀ (P : Φ.AffineChartData) (L : Type) [Field L] [Algebra E L]
  (t : P.A →+* E) (ρ : P.B →+* L), (∀ g, HasSectionValueAt φ.t (V := P.V) g (t g)) → IsGeneratingFiberMap t ρ →
    Algebra.Transcendental E L → Nonempty (φ.C.field ≃ₐ[E] L)

def ChartRigidityOfFiniteModuli : Prop := ∀ (Φ : NodalFamily2) (P : Φ.AffineChartData) (g : P.A), FiniteModuli2 Φ.π →
  (∀ τ ∈ Φ.T.basicOpen (U := P.V) g, Φ.HasSmoothFiberAt τ) → FiniteTranscendentalFiberMapsAway P.B g

def HasLocallyUnitRatios {X : Scheme.{0}} [IsIntegral X] (c : X → X.functionField) : Prop :=
  ∀ y, ∀ᶠ z in nhds y, IsUnitAt2 z (c y / c z)

def ForAllCompatiblePresentations (P : ∀ {X : Scheme.{0}} [IsIntegral X] {n n' : ℕ}, (X → X.functionField) →
    (Fin n → X.functionField) → (Fin n' → X.functionField) → ℕ → Prop) : Prop := ∀ (X : Scheme.{0}) [IsIntegral X]
  (n n' : ℕ) c (s : Fin n → X.functionField) (r : Fin n' → X.functionField) (k : ℕ), HasLocallyUnitRatios c →
    IsPresentation2 c s r k → P c s r k

def RelativeSemiampleFiniteCover : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] [CompactSpace X] (π : X ⟶ T) (c : X → X.functionField)
  (O : X → X.Opens), HasLocallyUnitRatios c → IsRelativelySemiample π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (W : Fin ν → X.Opens)
    (V : Fin ν → T.Opens) (η : Fin ν → X.functionField), ⨆ i, W i = ⊤ ∧ ∀ i, (∃ y, W i ≤ O y) ∧ W i ≤ π ⁻¹ᵁ V i ∧
      IsAffineOpen (V i) ∧ (∀ z, π z ∈ V i → η i / c z ^ m ∈ localRing2 z) ∧ ∀ z ∈ W i, IsUnitAt2 z (η i / c z ^ m)

def LocalPresentationRatioRegularity : Prop := ForAllCompatiblePresentations fun {X} _ _ _ c s r k => ∀ y, ∃ (O : X.Opens) (j : _), y ∈ O ∧ r j ≠ 0 ∧
  ∀ z ∈ O, ∀ (m : ℕ) η i, IsUnitAt2 z (η / c z ^ m) → s i ^ m / (r j ^ m * η ^ k) ∈ localRing2 z

def PresentationImageScaling : Prop := ForAllCompatiblePresentations fun {X} _ _ _ c s r k => ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ X) a b
  (m : ℕ), IsImage2 p s a → IsImage2 p r b → ∃ l ≠ 0, ∀ η G α G' i j, s i ^ m = G * r j ^ m * η ^ k → HasValueAt p G G' →
    HasValueAt p (η / c (pointImage p) ^ m) α → l * a i ^ m = G' * b j ^ m * α ^ k

def UniformChartScaleBounds : Prop := ∀ (Φ : NodalFamily2) (P : Φ.SmoothChartsGiveLogCharts) (n m : ℕ) (N : ℕ+), FiniteModuli2 Φ.π → ∃ (M c : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.RelativeHeightBounds E) (τ κ : φ.C.field) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E), φ.IsDualisingForm (κ • D E _ τ) → IsBoundedPlanePresentation n z G → ∃ Z : Finset (φ.C.field × φ.C.field × E),
      Z.card ≤ M ∧ (∀ z ∈ Z, IsGapSet τ M (c * (coefficientHeightSum3 G + finrank ℚ E)) z) ∧ ∀ (β : ℕ+ → Set φ.C.field)
        (η : Φ.K) η',
        IsHomogeneousGauge β → HasValuesInOnOpen φ.q (β N) P.U (insert (η / P.e ^ m) P.regularFunctionSpan) →
          HasValueAt φ.q (η / Φ.c (pointImage φ.q) ^ m) η' → ∃ z ∈ Z, ScaledPowerBound (β (N * N')) m (η' * κ ^ m) z

def UniformSectionDataOfFiniteModuli : Prop := ∀ (Φ : NodalFamily2) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n : ℕ),
  IsRelativelySemiample Φ.π Φ.c → FiniteModuli2 Φ.π → IsPresentation2 Φ.c s r k → ∃ m > 0, ∃ (M c : ℕ) (N : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.RelativeHeightBounds E) (x : φ.C.RationalPoint2) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E) a b, IsBoundedPlanePresentation n z G → IsImage2 (x.1 ≫ φ.i) s a → IsImage2 (x.1 ≫ φ.i) r b →
      HasBoundedSectionData x a b m k M N (c * (coefficientHeightSum3 G + finrank ℚ E))

end WeightedCopyFamily
end ArithmeticCore.SmoothCurveData
