/- Reading edition
Defines pairs of a curve, rational point and closed divisor, with vanishing, degree,
divisor ideals, monic coordinates, evaluation characters, and statements linking these to
good reduction.
-/

import P.GeometricBounds.I.IdealReductionHeightStatements
import P.Curves.C.CurveFunctionFieldDictionary

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries

def VanishesAt2 {X : Scheme.{0}} [IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

variable {F : Type} [Field F]

def HasEtaleReduction2 (C : SmoothCurveData F) (T : Set C.X) (O : ValuationSubring F) : Prop := ∃ (𝒳 Z : Scheme.{0})
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧ Etale (z ≫ t) ∧
      i ⁻¹' Set.range z = T

variable (F) in
structure Pair : Type 1 where
  C : SmoothCurveData F
  x : C.RationalPoint2
  Δ : Finset C.X
  closed : ∀ y ∈ Δ, IsClosed {y}
  off : x.centre2 ∉ Δ

namespace Pair
variable (P : Pair F)

def degree3 : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y

def HasEtaleReductionAt (O : ValuationSubring F) : Prop := P.C.HasEtaleReduction2 (insert P.x.centre2 P.Δ) O

def IsIdeal2 (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (regularOff2 j)) : Prop :=
  ∀ f (a : regularOff2 j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ P.Δ, VanishesAt2 y f)

def IsPolynomial2 (u : P.C.field) (f : F[X]) : Prop := F⟮u⟯ = ⊤ ∧ u ∉ localRing2 P.x.centre2 ∧ f.Monic ∧
  ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt2 y (aeval u p)

end Pair

def IsValue2 {C : SmoothCurveData F} (j : C.field →ₐ[F] F⸨X⸩) (y : C.RationalPoint2) (χ : regularOff2 j →ₐ[F] F) : Prop :=
  ∀ f (a : regularOff2 j), j f = a.1 → VanishesAt2 y.centre2 (f - algebraMap F _ (χ a))

def DivisorIdealExists : Prop := ∀ (F : Type) [Field F] [PerfectField F] (P : Pair F) j, IsExpansion2 P.x j →
  IsPointedCurve2 P.C.genus2 (regularOff2 j) ∧
    ∃ I, P.IsIdeal2 j I ∧ I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regularOff2 j ⧸ I) = P.degree3

def RadicalIdealGivesDivisor : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurveData F) (x : C.RationalPoint2) j
  (I : Ideal (regularOff2 j)), IsExpansion2 x j → I ≠ ⊥ → I.IsRadical → ∃ Δ h h', (Pair.mk C x Δ h h').IsIdeal2 j I

def PointEquivAlgHom : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurveData F) (x : C.RationalPoint2) j, IsExpansion2 x j →
  ∃ e : {y : C.RationalPoint2 // y ≠ x} ≃ (regularOff2 j →ₐ[F] F), ∀ y χ, IsValue2 j y.1 χ ↔ χ = e y

def GenusZeroMonicModels : Prop := ∀ (F : Type) [Field F] [PerfectField F], (∀ P : Pair F, (P.C.genus2 = 0 ↔ ∃ u f,
  P.IsPolynomial2 u f) ∧ ∀ u f, P.IsPolynomial2 u f → f.Separable ∧ f.natDegree = P.degree3) ∧
    ∀ f : F[X], f.Monic → f.Separable → ∃ (P : Pair F) (u : P.C.field), P.IsPolynomial2 u f

def PairGoodReductionCriteria : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (∀ j I, 0 < P.C.genus2 → IsExpansion2 P.x j → P.IsIdeal2 j I →
    (P.HasEtaleReductionAt O ↔ DivisorReduction2 P.C.genus2 I w.1)) ∧ ∀ u f, P.IsPolynomial2 u f → (P.HasEtaleReductionAt O ↔ GoodReduction3 f w)

def GoodReductionCriteria : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (x : C.RationalPoint2)
  (w : FinitePlace F) (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (C.HasGoodReduction2 O ↔ C.HasEtaleReduction2 {x.centre2} O) ∧
      ∀ j, 0 < C.genus2 → IsExpansion2 x j → (C.HasGoodReduction2 O ↔ GoodReduction2 C.genus2 (regularOff2 j) w.1)

def StepBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F)
  (I : Ideal A) (w : FinitePlace F), Function.Injective χ → (∀ a, a ∈ I ↔ ∀ i, χ i a = 0) →
    (DivisorReduction2 g I w.1 ↔ MarkedReduction2 g χ w.1)

end ArithmeticCore.SmoothCurveData
