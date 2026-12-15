/- Reading edition
Defines the curve y²+xy = x³+4tx²+tx and an inverse-norm integral over ℂ. States volume
bounds, invariant differential forms, height lower bounds, bad-prime norm bounds, torsion
separation and generation statements for the family.
-/

import P.Consequences.D.DivisionPolynomialStatements
import P.AbelianHeights.A.ArchimedeanTopFormHeightStatement
import P.AbelianHeights.A.AbelianHeightAndReductionStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.ArtinSchreier
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

def isOnFamilyCurve {F : Type} [CommRing F] (t : ℕ) (x y : F) : Prop := y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x

def IsGeneratingRelationPair (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ} (t : ℕ) (x y : Fin g → F) : Prop :=
  (∀ i, isOnFamilyCurve t (x i) (y i)) ∧ IntermediateField.adjoin K (Set.range x ∪ Set.range y) = ⊤

def inverseNormIntegral (t : ℕ) : ℝ≥0∞ := ∫⁻ z : ℂ, (‖z * (4 * z + 1) * (z + 4 * t)‖₊ : ℝ≥0∞)⁻¹

def InverseIntegralBound : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t → inverseNormIntegral t ≤ ENNReal.ofReal (C * t ^ (ε - 1))

def CurveProductFormBounds : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (g t : ℕ) (x y b : Fin g → F),
  IsGeneratingRelationPair K t x y → AlgebraicIndependent K b → ∃ m : ImportedTopFormModel K F g, (∀ i, (m.coord i : F) = x i) ∧
    (m.coeff : F) = ∏ i, (2 * y i + x i)⁻¹ ∧ ∀ s, 0 < m.archSqNorm2 s ∧ m.archSqNorm2 s ≤ (2 * inverseNormIntegral t) ^ g

def InvariantDifferentialLogForm : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (O : ValuationSubring F) (t : ℕ)
  (x y : F), isOnFamilyCurve t x y → ∃ a ∈ O, ∃ u : Fˣ, (2 * y + x)⁻¹ • D K F x = a • (u : F)⁻¹ • D K F u

def HeightLowerBoundFromVolume : Prop := ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (g : ℕ)
  (m : ImportedTopFormModel K F g) (V : ℝ), 0 < V → (∀ s, m.archSqNorm2 s ≤ ENNReal.ofReal V) →
    (∀ O : ValuationSubring F, InLogLattice2 O 1 (m.formIn2 K F)) →
      ((finrank ℚ K * (-Real.log V / 2) : ℝ) : EReal) ≤ m.relFaltingsHeight2

def BadPrimesNormBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
  ∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, (n : 𝓞 K) ∉ w.asIdeal) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def TorsionIntegralSeparation : Prop := ∀ (F : Type) [Field F] [DecidableEq F] (v : Valuation F ℝ≥0) (W : WeierstrassCurve ℤ)
  (n : ℕ) (x y x' y' : F) (h : (W.baseChange F).toAffine.Nonsingular x y)
  (h' : (W.baseChange F).toAffine.Nonsingular x' y'), v (W.Δ : ℤ) = 1 → v n = 1 → n • Affine.Point.some x y h = 0 →
    (v x ≤ 1 ∧ v y ≤ 1) ∧ (n • Affine.Point.some x' y' h' = 0 → v (x' - x) < 1 → v (y' - y) < 1 → x' = x ∧ y' = y)

def GenericPointSurjective : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (E : Type) [Field E] (i : E →+* X.functionField)
  (P : Spec (.of E) ⟶ X), Spec.map (CommRingCat.ofHom i) ≫ P = X.fromSpecStalk (genericPoint X) → Function.Surjective i

def ProductFunctionFieldGeneration : Prop := ∀ (K : Type) [Field K] (A B C : AbelianVariety2 K) (p : C.toOver ⟶ A.toOver)
  (q : C.toOver ⟶ B.toOver), IsIso (lift p q) → ∃ (i : A.functionField2 →ₐ[K] C.functionField2)
    (j : B.functionField2 →ₐ[K] C.functionField2), IntermediateField.adjoin K (Set.range i ∪ Set.range j) = ⊤

def ExistsGoodFamilyVariety : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (t g : ℕ), 0 < t →
  ∃ (A : AbelianVariety2 K) (x y : Fin A.dim → A.functionField2), A.dim = g ∧ IsGeneratingRelationPair K t x y ∧
    ∀ w : HeightOneSpectrum (𝓞 K), ((t * (16 * t - 1) : ℕ) : 𝓞 K) ∉ w.asIdeal → A.HasGoodReductionAt2 w

def TorsionSeparationReduction2 : Prop := ArithmeticResults.DivisionPolynomialMultiplication → TorsionIntegralSeparation
def ProductGenerationImplication : Prop := GenericPointSurjective → ProductFunctionFieldGeneration
def SlopeSharpReduction : Prop := ∀ C, Dual.IdealHeightBound2 C → Dual.AllVarietiesOccurInFamilies2 → Dual.ArchimedeanTopFormBound →
  InverseIntegralBound → CurveProductFormBounds → InvariantDifferentialLogForm → HeightLowerBoundFromVolume → BadPrimesNormBound → ExistsGoodFamilyVariety → SlopeSharp2

end ArithmeticCore.AbelianHeights2.ArtinSchreier
