/- Reading edition
Defines models glued from two integral closure charts and formulates properties of their
geometry, generic fibers, valuation centers and relationships with smooth proper curves.
-/

import P.Curves.S.SmoothModelReductionStatements

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 CategoryTheory AlgebraicGeometry

abbrev spec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom f)

structure Auxiliary3 (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K) : Type 1 where
  X : Scheme.{0}
  t : X ⟶ Spec (.of R)
  a : Spec (.of (integralClosureAdjoin R φ)) ⟶ X
  b : Spec (.of (integralClosureAdjoin R φ⁻¹)) ⟶ X
  openImmersionLeft : IsOpenImmersion a
  openImmersionRight : IsOpenImmersion b
  cover : Set.range a ∪ Set.range b = Set.univ
  leftComp : a ≫ t = spec (algebraMap R _)
  rightComp : b ≫ t = spec (algebraMap R _)
  meet : IsPullback (spec (Subalgebra.inclusion (le_sup_left (b := integralClosureAdjoin R φ⁻¹))).toRingHom)
    (spec (Subalgebra.inclusion (le_sup_right (a := integralClosureAdjoin R φ))).toRingHom) a b

def orthogonalCore : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) [IsProper t]
  (W : ValuationSubring X.functionField), (∀ a, constants2 t a ∈ W) → ∃! x : X, InvClosedOnUnits W (localRing2 x)

def RegularFunctionsAndAffineCenters : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) (U : X.Opens),
  genericPoint X ∈ U → (∀ a, constants2 t a ∈ regularFunctions U) ∧ (∀ f, f ∈ regularFunctions U ↔ ∀ x ∈ U, f ∈ localRing2 x) ∧
    (IsAffineOpen U → (∀ x ∈ U, ∀ f ∈ localRing2 x, ∃ s ∈ regularFunctions U, s ≠ 0 ∧ s⁻¹ ∈ localRing2 x ∧ s * f ∈ regularFunctions U) ∧
      ∀ W : ValuationSubring X.functionField, regularFunctions U ⊆ W → ∃ x ∈ U, InvClosedOnUnits W (localRing2 x))

def LocalAffinePresentation : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] (e : X.functionField ≃+* K),
  (∀ a, e (constants2 t a) = algebraMap R K a) → ∀ x : X, ∃ (U : X.Opens) (B : Subalgebra R K) (z : K), x ∈ U ∧
    IsAffineOpen U ∧ (B : Set K) = e '' regularFunctions U ∧ IsAffineChart B z

def ExistsEtaleAtlas : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (e : X.functionField ≃+* K),
  (∀ a, e (constants2 t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K), IsEtaleAtlas 𝒜

def ForModels2 (P : ∀ {F : Type} [Field F] (C : SmoothCurveData F) (O : ValuationSubring F) (𝒳 : Scheme.{0})
    (_ : 𝒳 ⟶ Spec (.of O)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (F : Type) [Field F] (C : SmoothCurveData F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t → IsPullback i C.hom t (spec O.subtype) → P C O 𝒳 t i

def GenericFiberOpenAndFunctionField : Prop := ForModels2 fun {F} _ C O 𝒳 t i => IsOpenImmersion i ∧ ∃ (_ : IsIntegral 𝒳)
  (e : 𝒳.functionField ≃+* C.field), ∀ a : O, e (constants2 t a) = algebraMap F C.field a

def SmoothModelRelativeDimensionOne : Prop := ForModels2 fun _ _ _ t _ => SmoothOfRelativeDimension 1 t

def CurveValuationProperties : Prop := ∀ (F : Type) [Field F] (C : SmoothCurveData F), IsOneVariableFunctionField F C.field ∧
  ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W}, ∀ x, (e x).1.toSubring = localRing2 x ∧
    ((e x).1 ≠ ⊤ → IsClosed {x} ∧ x ≠ genericPoint C.X)

def AlgebraicFunctionsAreConstant : Prop := ∀ (F : Type) [Field F] (C : SmoothCurveData F) (f : C.field), IsAlgebraic F f →
  ∃ c, algebraMap F C.field c = f

def PointsEquivPlaces : Prop := ∀ (F : Type) [Field F] (C : SmoothCurveData F),
  ∃ e : C.RationalPoint2 ≃ rationalValuationRings F C.field, ∀ x, (e x).1.toSubring = localRing2 x.centre2

def SubalgebrasOfAffinePairCover : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurveData F) (U V : C.X.Opens), C.IsAffinePairCover U V →
  ∃ A B : Subalgebra F C.field, CoveringAffinePair A B ∧ C.regularFunctionSpan U = A.toSubmodule ∧ C.regularFunctionSpan V = B.toSubmodule ∧
    C.regularFunctionSpan (U ⊓ V) = (A ⊔ B).toSubmodule

def ExtensionProperty : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurveData F) (e : C'.field →ₐ[F] C.field), ∃ f : C.X ⟶ C'.X,
  f ≫ C'.hom = C.hom ∧ C.X.fromSpecStalk (genericPoint C.X) ≫ f =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C'.X.fromSpecStalk (genericPoint C'.X)

def IntegralClosureOverlap : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 →
  (∀ f, f ∈ integralClosureAdjoin R φ ⊔ integralClosureAdjoin R φ⁻¹ ↔ ∃ n : ℕ, φ ^ n * f ∈ integralClosureAdjoin R φ) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_left (a := integralClosureAdjoin R φ) (b := integralClosureAdjoin R φ⁻¹))).toRingHom) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_right (a := integralClosureAdjoin R φ) (b := integralClosureAdjoin R φ⁻¹))).toRingHom)

def ExistsPresentation : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 → Nonempty (Auxiliary3 R φ)

def IntegralClosureModelSeparated : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : Auxiliary3 R φ), IsSeparated G.t

def ModelPropernessAndSmoothness : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : Auxiliary3 R φ), φ ≠ 0 →
  ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) →
    IsProper G.t) ∧ ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth R (integralClosureAdjoin R ψ)) → Smooth G.t)

def GluedModelGenericFiber : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (φ : K)
  (G : Auxiliary3 O φ), φ ≠ 0 → ∃ (G' : Auxiliary3 F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype)

def ModelGeometricallyIntegral : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : Auxiliary3 F φ),
  IsFunctionField2 F K → Transcendental F φ → GeometricallyIntegral G.t

def SmoothCurveOfIntegralClosureModel : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : Auxiliary3 F φ),
  IsFunctionField2 F K → Transcendental F φ → ∃ (C : SmoothCurveData F) (e : C.X ≅ G.X), e.hom ≫ G.t = C.hom ∧
    Nonempty (C.field ≃ₐ[F] K) ∧ ∃ U V, C.IsAffinePairCover U V

def HeightStatementEquivalence : Prop := ∀ (g r : ℕ) (ε B : ℝ), UniformExpansionBound g r ε B ↔ FunctionFieldDifferentialBound g r ε B

def FiniteModelRepresentatives : Prop := ∀ (F ι : Type) [Field F] [Finite ι] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)],
  ∃ (n : ℕ) (C : Fin n → SmoothCurveData F), n ≤ Nat.card ι ∧ ∀ (C' : SmoothCurveData F) (i : ι), Nonempty (C'.field ≃ₐ[F] K i) →
    ∃ j, C'.IsIsomorphic (C j)

end ArithmeticCore.SmoothCurveData
