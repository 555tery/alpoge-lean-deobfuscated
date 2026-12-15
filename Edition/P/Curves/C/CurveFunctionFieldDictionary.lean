/- Reading edition
Defines one-variable function fields in which the base field is relatively algebraically
closed. States how regular differentials, genus, rational points, Laurent expansions and
good reduction correspond to curve data.
-/

import P.GeometricBounds.F.FunctionFieldDifferentialBounds
import P.Arithmetic.A.ArithmeticCurveStatements

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 Module IntermediateField NumberField
open scoped LaurentSeries

section
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def IsOneVariableFunctionField : Prop := ∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K

def IsFunctionField2 : Prop := IsOneVariableFunctionField k K ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def regularFormsAtAllValuationRings : Submodule k Ω[K⁄k] := ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O), formsOn2 k O

def rationalValuationRings : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

end

def IsExpansion2 {F : Type} [Field F] {C : SmoothCurveData F} (x : C.RationalPoint2) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ localRing2 x.centre2

def CurveFunctionFieldComparison : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurveData F), IsFunctionField2 F C.field ∧
  C.forms2 = regularFormsAtAllValuationRings F C.field ∧ HasRiemannRochGenus F C.field C.genus2 ∧
    ∃ e : C.RationalPoint2 ≃ rationalValuationRings F C.field, ∀ x, (e x).1.toSubring = localRing2 x.centre2

def LocalExpansionsExist : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurveData F),
  (∀ x : C.RationalPoint2, ∃ j, IsExpansion2 x j) ∧ (∀ j : C.field →ₐ[F] F⸨X⸩, (∃ t, (j t).order = 1) → ∃ x, IsExpansion2 x j) ∧
    ∀ x : C.RationalPoint2, ∃ U : C.X.Opens, (U : Set C.X) = {x.centre2}ᶜ ∧
      ∀ j, IsExpansion2 x j → (regularOff2 j : Set F⸨X⸩) = j '' regularFunctions U

def GoodReductionCharacterization : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (C.HasGoodReduction2 O ↔ HasGoodGenusReduction C.field C.genus2 w.1)

def CurveFromFunctionField : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K], IsFunctionField2 F K →
  ∃ C : SmoothCurveData F, Nonempty (C.field ≃ₐ[F] K)

def UniformExpansionBound (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurveData F) (x : C.RationalPoint2) (j : C.field →ₐ[F] F⸨X⸩)
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))), finrank ℚ F ≤ r → C.genus2 = g → IsExpansion2 x j →
  C.IsGoodOutside2 S → ∀ m : ℕ, 0 < m → VectorDifferentialHeightBound m (extend2 (regularOff2 j) E) (m * finrank F E *
    ((1 + ε) * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + B))

end ArithmeticCore.SmoothCurveData
