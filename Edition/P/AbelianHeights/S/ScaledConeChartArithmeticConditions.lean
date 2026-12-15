/- Reading edition
Defines arithmetic conditions for two scaled cone charts and states how height estimates,
local integrality, transition coordinates and norm comparisons combine into an integer
encoding.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module AtlasAssembly

section Data

variable {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

def Cone.scaledCoordinates (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (s * t a)) fun j => algebraMap L L' s ^ 𝒞.wt j * y j

def hasPowerBasisExpansion {K : Type} [Field K] {m : ℕ} (θ : K) (n : ℤ) (N : Fin m → ℤ) (α : K) : Prop :=
  α = ∑ k, ((N k : K) / n) * θ ^ (k : ℕ)

def monicPolynomialOfRatios (m : ℕ) (n : ℤ) (N : Fin m → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ m + ∑ k : Fin m, Polynomial.C ((N k : ℚ) / n) * Polynomial.X ^ (k : ℕ)

variable (𝒞 L L') in
structure AuxiliaryPointData where
  scalar5 : L'
  primElt : L
  s : L
  G : L'
  A : 𝒞.Φ → L'

namespace AuxiliaryPointData

variable (D : AuxiliaryPointData 𝒞 L L')

def trivialAbelianVariety (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' := 𝒞.scaledCoordinates D.s t y

def omega (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) : L' := aeval (D.trivialAbelianVariety t y) (𝒞.W f) / D.G

def isValidScaledChart (g : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  IntermediateField.adjoin ℚ {D.scalar5} = ⊤ ∧ IntermediateField.adjoin ℚ {D.primElt} = ⊤ ∧ D.s ≠ 0 ∧
    D.G ≠ 0 ∧ ∑ f, D.A f * aeval (D.trivialAbelianVariety t y) (𝒞.W f) ^ g = D.G ^ g

def hasArchimedeanBounds (C : ℝ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ φ : L' →+* ℂ, ‖φ D.scalar5‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L' →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.scalar5 - ψ D.scalar5‖) ∧
  (∀ φ : L →+* ℂ, ‖φ D.primElt‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.primElt - ψ D.primElt‖) ∧
  (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-C) ≤ ‖φ (D.trivialAbelianVariety t y (Sum.inl a))‖) ∧
    ∀ v, ‖φ (D.trivialAbelianVariety t y v)‖ ≤ Real.exp C) ∧
  (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-C) ≤ ‖φ (D.omega t y f)‖) ∧
    ∀ f, ‖φ (D.omega t y f)‖ ≤ Real.exp C) ∧
  ∀ (φ : L' →+* ℂ) f, ‖φ (D.A f)‖ ≤ Real.exp C

def isIntegralAbove (q : ℕ) (α : L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → w.valuation L' α ≤ 1

def isPrimitiveAbove {ι : Type} (q : ℕ) (v : ι → L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
    (∀ i, w.valuation L' (v i) ≤ 1) ∧ ∃ i, w.valuation L' (v i) = 1

def hasLocalBoundsOn (S : Finset ℕ) (c₀ : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∃ θ : 𝓞 L, D.primElt = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  (∃ θ : 𝓞 L', D.scalar5 = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  ∀ q ∈ S, isPrimitiveAbove q (fun a => D.trivialAbelianVariety t y (Sum.inl a)) ∧
    (∀ j, isIntegralAbove q (D.trivialAbelianVariety t y (Sum.inr j))) ∧ (∀ f, isIntegralAbove q (D.A f)) ∧
    isPrimitiveAbove q (D.omega t y)

def GoodOutsidePrimes (S : Finset ℕ) (n : ℤ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ∈ S) ∧
  ∀ q : ℕ, q.Prime → q ∉ S →
    (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' (Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt)))) = 1 ∧
      w.valuation L' D.G = 1) ∧
    isPrimitiveAbove q (fun a => D.trivialAbelianVariety t y (Sum.inl a)) ∧
    (∀ j, isIntegralAbove q (D.trivialAbelianVariety t y (Sum.inr j))) ∧
    isPrimitiveAbove q (fun f => aeval (D.trivialAbelianVariety t y) (𝒞.W f))

variable (d₀ d' : ℕ)

def EncodesScaledChart (c : Bool) (t : 𝒞.θ → L) (y : 𝒞.η → L') (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (den c) ∧
  minpoly ℚ D.scalar5 = monicPolynomialOfRatios d' (ζ (den c)) (fun k => ζ (extMinpolyCoeffCoord c k)) ∧
  minpoly ℚ D.primElt = monicPolynomialOfRatios d₀ (ζ (den c)) (fun k => ζ (baseIndex6 c k)) ∧
  hasPowerBasisExpansion D.scalar5 (ζ (den c)) (fun k => ζ (embeddingCoord c k)) (algebraMap L L' D.primElt) ∧
  (∀ a, hasPowerBasisExpansion D.primElt (ζ (den c)) (fun k => ζ (baseVarCoord c a k)) (D.s * t a)) ∧
  (∀ j, hasPowerBasisExpansion D.scalar5 (ζ (den c)) (fun k => ζ (extVarCoord c j k)) (D.trivialAbelianVariety t y (Sum.inr j))) ∧
  hasPowerBasisExpansion D.scalar5 (ζ (den c)) (fun k => ζ (auxiliaryIndex c k)) D.G ∧
  ∀ f, hasPowerBasisExpansion D.scalar5 (ζ (den c)) (fun k => ζ (formCoeffCoord c f k)) (D.A f)

end AuxiliaryPointData

variable (d₀ d' : ℕ)

def encodesChartTransition (D liftData4 : AuxiliaryPointData 𝒞 L L') (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ sharedDen ∧ hasPowerBasisExpansion D.scalar5 (ζ sharedDen) (fun k => ζ (transitionCoord k)) liftData4.scalar5 ∧
    hasPowerBasisExpansion liftData4.scalar5 (ζ sharedDen) (fun k => ζ (inverseTransitionCoord k)) D.scalar5 ∧
    hasPowerBasisExpansion D.primElt (ζ sharedDen) (fun k => ζ (scaleCoord2 k)) (liftData4.s / D.s)

def AuxiliaryPointData.derivativeScaleNormPower (D : AuxiliaryPointData 𝒞 L L') (g a : ℕ) : ℚ :=
  Algebra.norm ℚ (algebraMap L L' (Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt))) * D.G) ^
    (g * a)

def chartNormRatio (D liftData4 : AuxiliaryPointData 𝒞 L L') (n denomNat : ℤ) (g e a a' : ℕ) : ℚ :=
  (n : ℚ) ^ a' * D.derivativeScaleNormPower g a *
      Algebra.norm ℚ (algebraMap L L' (liftData4.s / D.s)) ^ (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat /
    ((denomNat : ℚ) ^ a' * liftData4.derivativeScaleNormPower g a *
      Algebra.norm ℚ (algebraMap L L' (liftData4.s / D.s)) ^ (normExponent2 (𝒞 := 𝒞) g e a).toNat)

def primeSetPart (S : Finset ℕ) (A : ℤ) : ℕ := ∏ q ∈ S, q ^ padicValInt q A

def encodesRatioBezoutData (X : ℚ) (S : Finset ℕ) (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (stageFactor 1) ∧ IsCoprime (ζ (stageFactor 0)) (ζ (stageFactor 1)) ∧
    ((ζ (stageFactor 0) : ℚ) / ζ (stageFactor 1)) = X ∧ ζ (stageFactor 2) = primeSetPart S (ζ (stageFactor 0)) ∧
    ζ (stageFactor 0) = ζ (stageFactor 2) * ζ (stageFactor 3) ∧
    ζ (stageFactor 4) * ζ (stageFactor 1) + ζ (stageFactor 5) * ζ (stageFactor 2) = 1 ∧
    0 ≤ ζ (stageFactor 4) ∧ ζ (stageFactor 4) < ζ (stageFactor 2)

end Data

open AuxiliaryPointData

def normalizedLogHeight3 {L ι : Type} [Field L] [NumberField L] [Finite ι] (t : ι → L) : ℝ :=
  logHeight t / finrank ℚ L

def Cone.isAdmissibleChartPoint (𝒞 : Cone) (d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) {L L' : Type} [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Prop :=
  finrank ℚ L' ≤ d ∧ IntermediateField.adjoin L (Set.range y) = ⊤ ∧
    (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) ∧ aeval (𝒞.combineConeCoordinates t y) (𝒞.Δ α) ≠ 0 ∧
    t a₀ ≠ 0 ∧ (∃ f, aeval (𝒞.combineConeCoordinates t y) (𝒞.W f) ≠ 0) ∧
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (normalizedLogHeight3 t + 1)

def BoundedArchimedeanChartExistence : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.isAdmissibleChartPoint d K a₀ α t y →
      ∃ D : AuxiliaryPointData 𝒞 L L', D.isValidScaledChart g t y ∧ D.hasArchimedeanBounds C t y ∧
        logHeight ![(1 : L'), D.scalar5] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1) ∧
        logHeight ![(1 : L), D.primElt] / finrank ℚ L ≤ C * (normalizedLogHeight3 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1)

def ArchimedeanChartEncodingBound : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : AuxiliaryPointData 𝒞 L L'), 𝒞.isAdmissibleChartPoint d K a₀ α t y →
      D.isValidScaledChart g t y → D.hasArchimedeanBounds C₀ t y →
      logHeight ![(1 : L'), D.scalar5] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), D.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      ∃ ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.EncodesScaledChart _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ C * (normalizedLogHeight3 t + 1) ∧
        ∀ l, InComponent true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp C

def ExceptionalPrimeSetBound : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : AuxiliaryPointData 𝒞 L L') (n : ℤ), 𝒞.isAdmissibleChartPoint d K a₀ α t y →
      D.isValidScaledChart g t y → D.hasArchimedeanBounds C₀ t y →
      logHeight ![(1 : L'), D.scalar5] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), D.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      0 < n → Real.log n ≤ C₀ * (normalizedLogHeight3 t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.GoodOutsidePrimes S n t y ∧
        ∑ q ∈ S, Real.log q ≤ C * (normalizedLogHeight3 t + 1)

def LocallyBoundedChartExistence : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ (c₀ : ℕ) (C : ℝ), 0 < c₀ ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : AuxiliaryPointData 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.isAdmissibleChartPoint d K a₀ α t y → D.isValidScaledChart g t y → D.hasArchimedeanBounds C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.GoodOutsidePrimes S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (normalizedLogHeight3 t + 1) →
      ∃ liftData4 : AuxiliaryPointData 𝒞 L L', liftData4.isValidScaledChart g t y ∧ liftData4.hasLocalBoundsOn S c₀ t y ∧
        logHeight ![(1 : L'), liftData4.scalar5] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1) ∧
        logHeight ![(1 : L), liftData4.primElt] / finrank ℚ L ≤ C * (normalizedLogHeight3 t + 1) ∧
        logHeight ![(1 : L), liftData4.s / D.s] / finrank ℚ L ≤ C * (normalizedLogHeight3 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), liftData4.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1)) ∧
        logHeight ![(1 : L'), liftData4.G] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), liftData4.A f] / finrank ℚ L' ≤ C * (normalizedLogHeight3 t + 1)

def LocalChartEncodingBound : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (liftData4 : AuxiliaryPointData 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.isAdmissibleChartPoint d K a₀ α t y → liftData4.isValidScaledChart g t y → liftData4.hasLocalBoundsOn S c₀ t y →
      logHeight ![(1 : L'), liftData4.scalar5] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), liftData4.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      (∀ v, logHeight ![(1 : L'), liftData4.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      logHeight ![(1 : L'), liftData4.G] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      (∀ f, logHeight ![(1 : L'), liftData4.A f] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      ∃ ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, liftData4.EncodesScaledChart _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ C * (normalizedLogHeight3 t + 1) ∧
        ∀ l, InComponent false l → ArithmeticCore.integerLogHeight (ζ l) ≤ C * (normalizedLogHeight3 t + 1)

def ChartTransitionEncodingBound : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D liftData4 : AuxiliaryPointData 𝒞 L L'), 𝒞.isAdmissibleChartPoint d K a₀ α t y →
      D.isValidScaledChart g t y → liftData4.isValidScaledChart g t y →
      logHeight ![(1 : L'), D.scalar5] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L'), liftData4.scalar5] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), D.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), liftData4.s / D.s] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      ∃ ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, encodesChartTransition _ _ D liftData4 ζ ∧
        ∀ l : SharedCoord (finrank ℚ L) (finrank ℚ L'), ArithmeticCore.integerLogHeight (ζ (Sum.inr (Sum.inl l))) ≤
          C * (normalizedLogHeight3 t + 1)

def RatioBezoutEncodingBound : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (X : ℚ) (S : Finset ℕ), X ≠ 0 → (∀ q ∈ S, q.Prime) →
    ∃ ζ : Fin 6 → ℤ, ∀ ζ' : AtlasAssembly 𝒞 d₀ d' → ℤ, (∀ i, ζ' (stageFactor i) = ζ i) →
      encodesRatioBezoutData _ _ X S ζ' ∧ ∀ i, ArithmeticCore.integerLogHeight (ζ i) ≤ 2 * logHeight₁ X + 1

def NormRatioNumeratorPartLowerBound : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D liftData4 : AuxiliaryPointData 𝒞 L L') (n denomNat : ℤ) (S : Finset ℕ),
      𝒞.isAdmissibleChartPoint d K a₀ α t y → D.isValidScaledChart g t y → D.hasArchimedeanBounds C₀ t y →
      (∀ q ∈ S, q.Prime) → D.GoodOutsidePrimes S n t y → 0 < n →
      liftData4.isValidScaledChart g t y → liftData4.hasLocalBoundsOn S c₀ t y → 0 < denomNat →
      (∀ q ∈ S, padicValInt q denomNat ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L') - e * normalizedLogHeight3 t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * normalizedLogHeight3 t -
          C * (a + a' + 1) ≤
        Real.log (primeSetPart S (chartNormRatio D liftData4 n denomNat g e a a').num)

def ChartEncodingEquationValidity : Prop :=
  ∀ (𝒞 : Cone) (g e d a a' : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) (L L' : Type) [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (D liftData4 : AuxiliaryPointData 𝒞 L L') (S : Finset ℕ) (ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ),
    𝒞.isAdmissibleChartPoint d K a₀ α t y → D.isValidScaledChart g t y → liftData4.isValidScaledChart g t y →
    D.EncodesScaledChart _ _ true t y ζ → liftData4.EncodesScaledChart _ _ false t y ζ → encodesChartTransition _ _ D liftData4 ζ →
    encodesRatioBezoutData _ _ (chartNormRatio D liftData4 (ζ (den true)) (ζ (den false)) g e a a') S ζ →
    (∀ i, eval ζ (allEquations (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') g e a a' i) = 0) ∧
      eval ζ (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ≠ 0

def NormRatioHeightBound : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D liftData4 : AuxiliaryPointData 𝒞 L L') (n denomNat : ℤ),
      𝒞.isAdmissibleChartPoint d K a₀ α t y → D.isValidScaledChart g t y → liftData4.isValidScaledChart g t y →
      logHeight ![(1 : L), D.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), liftData4.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L'), liftData4.G] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), liftData4.s / D.s] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      0 < n → 0 < denomNat → Real.log n ≤ C₀ * (normalizedLogHeight3 t + 1) →
      Real.log denomNat ≤ C₀ * (normalizedLogHeight3 t + 1) →
      chartNormRatio D liftData4 n denomNat g e a a' ≠ 0 ∧
        logHeight₁ (chartNormRatio D liftData4 n denomNat g e a a') ≤ C * (a + a' + 1) * (normalizedLogHeight3 t + 1)

def AssemblyFromScaledChartBounds : Prop :=
  weightedHeightBound → BoundedArchimedeanChartExistence → ArchimedeanChartEncodingBound → ExceptionalPrimeSetBound →
    LocallyBoundedChartExistence → LocalChartEncodingBound → ChartTransitionEncodingBound → RatioBezoutEncodingBound → NormRatioHeightBound → NormRatioNumeratorPartLowerBound →
    ChartEncodingEquationValidity → stageHeightBound

def ArchimedeanChartFromEstimates : Prop :=
  separatedGeneratorAtScale → archimedeanScalingExists → archimedeanBezoutPower → weightedIntegralityBound →
    discrGrowthBound → BoundedArchimedeanChartExistence

def ArchimedeanEncodingFromCoordinates : Prop := powerBasisCoefficientBounds → PrimitiveElementHeightBounds → ArchimedeanChartEncodingBound

def LocalChartFromEstimates : Prop :=
  boundedIndexGenerator → primeAdaptedScaling → boundedBezoutPower → weightedIntegralityBound →
    discrGrowthBound → LocallyBoundedChartExistence

def LocalEncodingFromCoordinates : Prop := powerBasisCoefficientBounds → PrimitiveElementHeightBounds → LocalChartEncodingBound

def TransitionEncodingFromHeights : Prop := PrimitiveElementHeightBounds → ChartTransitionEncodingBound


def ExceptionalPrimesFromHeights : Prop := PrimitiveElementHeightBounds → ExceptionalPrimeSetBound

def NormRatioBoundFromHeights : Prop := PrimitiveElementHeightBounds → NormRatioHeightBound

end ArithmeticCore.AbelianHeights2
