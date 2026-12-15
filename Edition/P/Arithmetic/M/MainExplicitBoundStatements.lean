/- Reading edition
Defines the explicit tower exponents, the logarithmic power error term, a projective
height bound property and the main period, Lang and degree adjusted bound statements.
-/

module
public import P.Arithmetic.L.LangVojtaExplicitInequalities
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField MvPolynomial Module ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2
    ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps

def mainExponent (g : ℕ) : ℕ := expTower 8 (10 ^ 25 * (g + 1) ^ 2)

def degreeExponent3 (g : ℕ) : ℕ := expTower 8 (10 ^ 27 * (g + 1) ^ 4)

def logPowerErrorBound (B d : ℕ) (L : ℝ) : ℝ := B * (L / d + (1 + Real.log d) ^ B)

def ProjectiveHeightBound3 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ImportedProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField2),
    let w := indeterminateValues2 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize2 g t (w o)) →
      (∀ i, QuotOfSize2 g w (f i)) → BigDivisorial2 k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPoint2 x → x b ≠ 0 →
        (Exceptional2 (e g (finrank ℚ F)) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def MainPeriodBound : Prop := DivisorialFormHeightBound (fun g _ => mainExponent g) fun g _ d L => logPowerErrorBound (mainExponent g) d L
def MainLangBound : Prop := LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) mainExponent
  (fun g _ => mainExponent g) fun g d L => logPowerErrorBound (mainExponent g) d L
def MainProjectiveBound : Prop :=
  ProjectiveHeightBound3 (fun g _ => degreeExponent3 g) fun g d L => logPowerErrorBound (degreeExponent3 g) d L
def MainPeriodSpecializationBound : Prop := ProofSteps.chartBoundsStatement mainExponent
def MainSharpLangVojta : Prop := ProofSteps.ImportedSharpLangVojtaWith mainExponent
def MainDegreeAdjustedBound : Prop :=
  ProjectiveHeightBound3 (growthValue degreeExponent3) fun g d L => degreeExponent3 g * (L / d) + degreeExponent3 (g + d)

end ArithmeticCore.EffectiveTranscendence
