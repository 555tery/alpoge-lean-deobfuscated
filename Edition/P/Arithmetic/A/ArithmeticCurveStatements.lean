/- Reading edition
Defines smooth proper geometrically integral curves, their genus, rational points and good
reduction, and formulates comparison, uniform boundedness and finiteness statements.
-/

import Mathlib

noncomputable section
namespace ArithmeticCore
open CategoryTheory AlgebraicGeometry Module

def SmoothCurveData.formsOn2 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurveData.constants2 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurveData.localRing2 {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

def SmoothCurveData.regularFunctions {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) : Set X.functionField :=
  {f | ∃ (h : genericPoint X ∈ U) (a : Γ(X, U)), X.presheaf.germ U _ h a = f}

structure SmoothCurveData (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurveData
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurveData F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants2 C.hom).toAlgebra

def forms2 : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn2 F (localRing2 x)

def genus2 : ℕ := finrank F C.forms2

def RationalPoint2 : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

def RationalPoint2.centre2 {C : SmoothCurveData F} (x : C.RationalPoint2) : C.X := x.1 (IsLocalRing.closedPoint F)

def HasGoodReduction2 (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

def IsIsomorphic (C' : SmoothCurveData F) : Prop := ∃ e : C.X ≅ C'.X, e.hom ≫ C'.hom = C.hom

def regularFunctionSpan (U : C.X.Opens) : Submodule F C.field := Submodule.span F (regularFunctions U)

def IsAffinePairCover (U V : C.X.Opens) : Prop := IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤

abbrev CechQuotient (U V : C.X.Opens) : Type :=
  C.regularFunctionSpan (U ⊓ V) ⧸ (C.regularFunctionSpan U ⊔ C.regularFunctionSpan V).submoduleOf (C.regularFunctionSpan (U ⊓ V))

def GenusComparison : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurveData F), FiniteDimensional F C.forms2 ∧
  (∃ U V, C.IsAffinePairCover U V) ∧ ∀ U V, C.IsAffinePairCover U V → FiniteDimensional F (C.CechQuotient U V) ∧ finrank F (C.CechQuotient U V) = C.genus2

def Birational2 : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurveData F),
  C.IsIsomorphic C' ↔ Nonempty (C.field ≃ₐ[F] C'.field)

open NumberField IsDedekindDomain

def RationalPointBoundByGenusAndDegree (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F), 2 ≤ C.genus2 →
  ENat.card C.RationalPoint2 ≤ G (C.genus2 + finrank ℚ F)

def IsGoodOutside2 {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.HasGoodReduction2 (l.valuation F).valuationSubring

def ShafarevichFiniteness : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
  2 ≤ g → ∃ (n : ℕ) (C : Fin n → SmoothCurveData F), ∀ C' : SmoothCurveData F, C'.genus2 = g → C'.IsGoodOutside2 S →
    ∃ i, C'.IsIsomorphic (C i)

def PointedCurveExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (C : SmoothCurveData F) (S : Finset (HeightOneSpectrum (𝓞 F))), C.genus2 = g ∧ Nonempty C.RationalPoint2 ∧ C.IsGoodOutside2 S

end SmoothCurveData
end ArithmeticCore
