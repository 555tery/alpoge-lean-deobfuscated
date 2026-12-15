/- Reading edition
Defines regular tensor differentials, complex masses, and local section height bounds,
then formulates their compatibility with base change, expansions, and polar forms.
-/

import P.Curves.A.ArithmeticHeightBoundPredicates

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def power2 (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω

def pluriformsOn2 (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

variable {k m} in
def IsLogarithmic2 (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • power2 k m (u⁻¹ • D k K u)

end

def HasComplexValue {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

variable {F : Type} [Field F] (C : SmoothCurveData F)

def pluriforms2 (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, pluriformsOn2 F m (localRing2 y)

def mass2 (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasComplexValue q.1 t T ∧ HasComplexValue q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)

variable {C}

def IsParameter2 (x : C.RationalPoint2) (t : C.field) : Prop := ∀ f, VanishesAt2 x.centre2 f ↔ ∃ a ∈ localRing2 x.centre2, f = t * a

def PluriformTangentCondition (x : C.RationalPoint2) (T : Set C.X) (m : ℕ) (t s : C.field) (a : F) : Prop :=
  s • power2 F m (D F _ t) ∈ C.pluriforms2 T m ∧ VanishesAt2 x.centre2 (s - algebraMap F _ a) ∧ a ≠ 0

def CanonicalLe2 [NumberField F] (x : C.RationalPoint2) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)
  (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field) (a' : FinitePlace F → F),
  IsParameter2 x t → (∀ v, PluriformTangentCondition x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.mass2 σ m (s v) t ≤ 1) →
  (∀ v, PluriformTangentCondition x T m t (s' v) (a' v) ∧ IsLogarithmic2 (s' v • power2 F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def IsBaseChange2 {E : Type} [Field E] [Algebra F E] {C' : SmoothCurveData E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

def CanonicalHeightWith2 (g n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (C' : SmoothCurveData E) (p : C'.X ⟶ P.C.X) (x' : C'.RationalPoint2) S,
  finrank ℚ F ≤ r → P.C.genus2 = g → P.Δ.card = n → P.degree3 = n → IsBaseChange2 p → p x'.centre2 = P.x.centre2 →
  P.IsGoodOutside2 S → ∀ m : ℕ, 0 < m → CanonicalLe2 x' (p ⁻¹' P.Δ) m (m * finrank F E * bound S a b B)

def ParameterAndMassInvariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (m : ℕ),
  (∀ x : C.RationalPoint2, ∃ t, IsParameter2 x t ∧ Transcendental F t) ∧ ∀ t : C.field, Transcendental F t →
    (Function.Bijective fun s : C.field => s • power2 F m (D F _ t)) ∧ ∀ (σ : F →+* ℂ) (s s' t' : C.field), 0 < m →
      s • power2 F m (D F _ t) = s' • power2 F m (D F _ t') → C.mass2 σ m s t = C.mass2 σ m s' t'

def CurveBaseChangeProperties2 : Prop := ∀ (F E : Type) [Field F] [PerfectField F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : SmoothCurveData F), (∃ (C' : SmoothCurveData E) (p : C'.X ⟶ C.X), IsBaseChange2 p) ∧ ∀ (C' : SmoothCurveData E)
    (p : C'.X ⟶ C.X), IsBaseChange2 p → C'.genus2 = C.genus2 ∧ ∃ e : C.RationalPoint2 → C'.RationalPoint2,
      (∀ x, p ⁻¹' {x.centre2} = {(e x).centre2}) ∧ ∀ x j, IsExpansion2 x j → ∃ j', IsExpansion2 (e x) j' ∧
        regularOff2 j' = extend2 (regularOff2 j) E ∧ ∀ y χ χ', IsValue2 j y χ → (IsValue2 j' (e y) χ' ↔
          ∀ (c : regularOff2 j) (c' : regularOff2 j'), c'.1 = c.1.map (algebraMap F E) → χ' c' = algebraMap F E (χ c))

def SectionHeightIffPolarForms : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (x : C.RationalPoint2) j (n m : ℕ)
  (y : Fin n → C.RationalPoint2) (χ : Fin n → regularOff2 j →ₐ[F] F) (h : ℝ), IsExpansion2 x j → 0 < m →
  (∀ i, IsValue2 j (y i) (χ i)) → (CanonicalLe2 x (.range fun i => (y i).centre2) m h ↔ PolarFormsLe2 m χ h)

def SectionHeightEquivalences : Prop := ∀ (g r : ℕ) (a b B : ℝ), (CanonicalHeightWith2 g 0 r a b B ↔ HeightWith2 g r a b B) ∧
  ∀ n, CanonicalHeightWith2 g n r (1 + a) (1 + a) B ↔ PoleHeightAt2 g n r a B

end ArithmeticCore.SmoothCurveData
