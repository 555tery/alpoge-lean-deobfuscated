/- Reading edition
Defines a valuation-wise integrality condition for forms and the explicit Lang–Vojta style
height inequalities with two error shapes, bundled with computability of the resulting
bound functions.
-/

module
public import P.Vojta.E.EffectiveAtlasAndHeightStatements

@[expose] public section

namespace ArithmeticCore.ProofSteps
def weakAckermannBound : ℕ → ℕ := V.Vojta.jump2^[3] V.Main7.weakAckermannBound
def heightThreshold5 : ℕ → ℕ := V.Vojta.jump2^[3] V.Main7.strongAckermannBound
end ArithmeticCore.ProofSteps

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.EffectiveHeights

def IsDivisorialForm2 (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial2 ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.logJacobian2 u ≠ 0 ∧ f / (P.x b ^ k * P.logJacobian2 u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)

def DivisorialFormHeightBound (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), FormsBounded2 g P T m k f →
    (∀ i, IsDivisorialForm2 P m k (f i)) → (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y →
      Exceptional2 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def ImportedPairHeightWith : Prop := DivisorialFormHeightBound (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def chartBoundsStatement : Prop := DivisorialFormHeightBound (growthValue G) fun g m d L => m * (L / d) + G (g + d)
def ImportedLangVojtaWith : Prop :=
  LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def ImportedSharpLangVojtaWith : Prop :=
  LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) G (growthValue G) fun g d L => G g * (L / d) + G (g + d)

def ExplicitInequalities2 : Prop :=
  (Computable weakAckermannBound ∧ ImportedPairHeightWith weakAckermannBound ∧ ImportedLangVojtaWith weakAckermannBound ∧ SchemeSetting2.ImportedBombieriLangWith weakAckermannBound) ∧
    Computable heightThreshold5 ∧ chartBoundsStatement heightThreshold5 ∧ ImportedSharpLangVojtaWith heightThreshold5

end ArithmeticCore.ProofSteps
