/- Reading edition
Defines height functions on pointed curves with marked divisors over number fields, height
values from presented families, the conductor, and statements bounding heights by (1+ε)
times conductor plus a constant.
-/

import P.Curves.M.MarkedNodalFamiliesAndHeightInputs

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def PairFunction2 : Type 1 := ∀ (F : Type) [Field F] [NumberField F], Pair F → ℝ

def PointedFamily2.HasHeight2 (Φ : PointedFamily2) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : Pair F) (w : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : P.Split2 E n) (t : Spec (.of E) ⟶ Φ.T)
    (i : σ.C.X ⟶ Φ.X) (a : Fin ν → E) (b : Fin ν' → E), IsPullback i σ.C.hom Φ.π t ∧
      i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧ IsImage2 (σ.x.1 ≫ i) s a ∧ IsImage2 (σ.x.1 ≫ i) r b ∧
        w = (logHeight a - logHeight b) / (k * finrank ℚ E)

def IsModuliHeight (γ n : ℕ) (h : PairFunction2) : Prop := ∃ (Φ : PointedFamily2) (ν ν' : ℕ)
  (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ) (c : ℝ), IsAmple2 Φ.π Φ.chartRatio ∧
    Φ.FiniteModuli2 (n - 1) ∧ 0 < k ∧ IsPresentation2 Φ.chartRatio s r k ∧ ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.genus2 = γ → P.degree3 = n - 1 → ∃ w, Φ.HasHeight2 s r k (n - 1) P w ∧ |h F P - w| ≤ c

def Pair.badPlaces {F : Type} [Field F] [NumberField F] (P : Pair F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {l | ¬ P.HasEtaleReductionAt (l.valuation F).valuationSubring}

def Pair.normalizedLogConductor2 {F : Type} [Field F] [NumberField F] (P : Pair F) : ℝ :=
  (∑ᶠ l ∈ P.badPlaces, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F

def BadLocusFinite : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.badPlaces.Finite

def HeightConductorInequality : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, IsModuliHeight γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus2 = γ → P.degree3 = n - 1 →
    h F P ≤ (1 + ε) * P.normalizedLogConductor2 + C

def GenusZeroFourPointHeightExists : Prop := ∃ h, IsModuliHeight 0 4 h

end ArithmeticCore.SmoothCurveData
