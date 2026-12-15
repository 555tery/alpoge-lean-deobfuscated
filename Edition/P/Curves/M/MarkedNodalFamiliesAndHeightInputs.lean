/- Reading edition
Defines marked nodal families, splitting data for divisors, logarithmic height bounds and
genus-specific reductions to bounded plane models and canonical height estimates.
-/

import P.Curves.F.FamilyDifferentialsAndHeightBounds

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open CategoryTheory AlgebraicGeometry Module NumberField Height

def IsAmple2 {X T : Scheme.{0}} [IsIntegral X] (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ (O : X.Opens), ∀ y ∈ O,
  ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField), π y ∈ V ∧ IsUnitAt2 y (s / c y ^ m) ∧
    ∀ z, π z ∈ V → s / c z ^ m ∈ localRing2 z ∧ (IsUnitAt2 z (s / c z ^ m) → z ∈ O)

structure PointedFamily2 : Type 1 extends NodalFamily2 where
  Z : Scheme.{0}
  z : Z ⟶ X
  [closed : IsClosedImmersion z]
  [etale : Etale (z ≫ π)]
  f : X → X.functionField
  equation2 : ∀ y, ∃ (U : X.affineOpens) (h : genericPoint X ∈ U.1) (a : Γ(X, U.1)), y ∈ U.1 ∧
    z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, IsUnitAt2 w ((X.presheaf.germ U.1 _ h a : X.functionField) / f w)

structure Pair.Split2 {F : Type} [Field F] (P : Pair F) (E : Type) [Field E] [Algebra F E] (n : ℕ) : Type 1 where
  C : SmoothCurveData E
  p : C.X ⟶ P.C.X
  x : C.RationalPoint2
  y : Fin n → C.RationalPoint2
  change : IsBaseChange2 p
  point : p x.centre2 = P.x.centre2
  injective : Function.Injective y
  divisor : p ⁻¹' P.Δ = Set.range fun j => (y j).centre2

def ForSplits2 (g n d : ℕ) (Q : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {P : Pair F}, P.Split2 E n → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) → Prop) : Prop := ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pair F) (σ : P.Split2 E n) S,
    finrank ℚ F ≤ d → P.C.genus2 = g → P.IsGoodOutside2 S → Q σ S

namespace PointedFamily2
attribute [instance] closed etale
variable (Φ : PointedFamily2)

def chartRatio (y : Φ.X) : Φ.X.functionField := Φ.c y / Φ.f y

def FiniteModuli2 (n : ℕ) : Prop := ∀ (K : Type) [Field K] (C : SmoothCurveData K) (x : C.RationalPoint2) (y : Fin n → C.RationalPoint2),
  Function.Injective y → x ∉ Set.range y → {q : Spec (.of K) ⟶ Φ.X | ∃ i : C.X ⟶ Φ.X, IsPullback i C.hom Φ.π (q ≫ Φ.π) ∧
    x.1 ≫ i = q ∧ ∀ j, i (y j).centre2 ∈ Set.range Φ.z}.Finite

def HeightAt2 {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k g n d : ℕ) (ε B : ℝ) :
    Prop := ForSplits2 g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ (t : Spec (.of E) ⟶ Φ.T) (i : σ.C.X ⟶ Φ.X) a b,
    IsPullback i σ.C.hom Φ.π t → i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ → IsImage2 (σ.x.1 ≫ i) s a → IsImage2 (σ.x.1 ≫ i) r b →
      logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end PointedFamily2

def PointedHeight2 (g n : ℕ) : Prop := ∀ (Φ : PointedFamily2) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField)
  (r : Fin ν' → Φ.X.functionField) (k : ℕ), IsAmple2 Φ.π Φ.chartRatio → Φ.FiniteModuli2 n → 0 < k →
    IsPresentation2 Φ.chartRatio s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.HeightAt2 s r k g n d ε B

def SplittingProperties2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (E : Type) [Field E] [NumberField E]
  [Algebra F E], (∀ n, P.Split2 E n → n = P.degree3) ∧ ∃ (E' : Type) (_ : Field E') (_ : NumberField E')
    (_ : Algebra F E') (_ : Algebra E E') (_ : IsScalarTower F E E'), Nonempty (P.Split2 E' P.degree3)

def ThreePointLineFamilyExists : Prop := ∃ (Φ : PointedFamily2) (s : Fin 2 → Φ.X.functionField), IsAmple2 Φ.π Φ.chartRatio ∧
  Φ.FiniteModuli2 3 ∧ IsPresentation2 Φ.chartRatio s ![1] 1 ∧ ∀ a : ℚ, a ≠ 0 → a ≠ 1 → ∃ (P : Pair ℚ) (σ : P.Split2 ℚ 3) (t : _)
    (i : σ.C.X ⟶ Φ.X), P.C.genus2 = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
      IsImage2 (σ.x.1 ≫ i) s ![a, 1]

def DivisorFormsAt2 (g n d : ℕ) (ε B : ℝ) : Prop := ForSplits2 g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ m : ℕ, 0 < m →
  CanonicalLe2 σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def BoundedMarkedPlaneModel {E : Type} [Field E] [NumberField E] {C : SmoothCurveData E} (Y : Set C.RationalPoint2) (n : ℕ) (H : ℝ) : Prop :=
  ∃ (E' L : Type) (_ : Field E') (_ : NumberField E') (_ : Field L) (_ : Algebra E E') (_ : Algebra E' L)
    (e : C.field →+* L) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) E'),
    (∀ a, e (algebraMap E _ a) = algebraMap E' L (algebraMap E E' a)) ∧ IntermediateField.adjoin E' (Set.range e) = ⊤ ∧
    IsBoundedPlanePresentation n z G ∧ Transcendental E' (z 0) ∧ coefficientHeightSum3 G ≤ finrank E E' * H ∧ ∀ y ∈ Y, ∃ W : ValuationSubring L,
      (∀ f, e f ∈ W ↔ f ∈ localRing2 y.centre2) ∧
        (z 0 ∉ W ∨ ∃ a, W.valuation (z 0 - algebraMap E' L a) < 1 ∧ logHeight₁ a ≤ finrank E E' * H)

def UniformMarkedPlaneModels (g n : ℕ) : Prop := ∀ d : ℕ, ∃ (N : ℕ) (A : ℝ), ForSplits2 g n d fun {F E} _ _ _ _ _ _ σ S =>
  BoundedMarkedPlaneModel (insert σ.x (Set.range σ.y)) N (finrank F E * bound S A A A)

def LogHeightOfCanonicalAndModels : Prop := ∀ g n : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, DivisorFormsAt2 g n d ε B) → UniformMarkedPlaneModels g n →
  PointedHeight2 g n

def CanonicalHeightOfPairHeight : Prop := ∀ (g n d : ℕ) (ε B : ℝ), 0 < g → PairHeightAt2 g n d ε B → DivisorFormsAt2 g n d ε (B + 4 * d)

def GenusZeroBoundsOfLineHeight : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ (d : ℕ) (ε B : ℝ), LineHeightWith2 n d (1 + ε) (1 + ε) B → DivisorFormsAt2 0 n d ε (B + 4 * d)) ∧
    ((∀ d : ℕ, ∃ B, LineHeightWith2 n d 2 2 B) → UniformMarkedPlaneModels 0 n)

def GenusOneModelsOfPairHeight : Prop := ∀ n : ℕ, (∀ d : ℕ, ∃ B, PairHeightAt2 1 n d 1 B) → UniformMarkedPlaneModels 1 n

def BoundedIrreduciblePlaneModels (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurveData F) S, finrank ℚ F ≤ d → C.genus2 = g → C.IsGoodOutside2 S → ∃ z : Fin 2 → C.field,
    ∃ G : MvPolynomial (Fin 2) F, IsBoundedPlanePresentation n z G ∧ Irreducible G ∧ coefficientHeightSum3 G ≤ bound S A A A

def HigherGenusPlanePointHeight : Prop := ∀ d n : ℕ, ∃ A : ℝ, ∀ (E : Type) [Field E] [NumberField E] (i : E →+* AlgebraicClosure ℚ)
  (G : MvPolynomial (Fin 2) E) (C : SmoothCurveData (AlgebraicClosure ℚ)) (z : Fin 2 → C.field) (a : Fin 2 → E),
  finrank ℚ E ≤ d → 2 ≤ C.genus2 → IsBoundedPlanePresentation n z (G.map i) → Irreducible (G.map i) →
  Transcendental (AlgebraicClosure ℚ) (z 0) → MvPolynomial.eval a G = 0 →
    ∀ j, logHeight₁ (a j) ≤ A * (coefficientHeightSum3 G + Real.log |(discr E : ℝ)| + 1)

def MarkedModelsOfPlanePointHeight : Prop := ∀ g n : ℕ, 2 ≤ g → BoundedIrreduciblePlaneModels g → HigherGenusPlanePointHeight → UniformMarkedPlaneModels g n

def NonsmoothNodalFamilyExists : Prop := ∃ Φ : NodalFamily2, IsRelativelySemiample Φ.π Φ.c ∧ FiniteModuli2 Φ.π ∧ ¬ Smooth Φ.π ∧
  ∃ (n n' : ℕ) (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField), IsPresentation2 Φ.c s r 1

end ArithmeticCore.SmoothCurveData
