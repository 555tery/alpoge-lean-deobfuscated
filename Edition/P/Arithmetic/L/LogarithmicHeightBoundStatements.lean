/- Reading edition
Defines nonzero common zeros of parameterized forms and formulates logarithmic height
bounds involving sections, general type, exceptional specializations, and entire curves.
-/

import P.Arithmetic.V.VolumeAndHyperbolicHeightStatements
import P.Hyperbolicity.P.ProjectiveDiscChainSeparation

noncomputable section

namespace ArithmeticCore.ProjectiveHeights2

open MvPolynomial NumberField Module Height V.SchemeSetting2 V.Vojta HeightTransfer2 Hyperbolic2 Brody2

def zerosAt2 {M : ℕ} {R : Type} [CommRing R] (θ : R) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)) :
    Set (Fin (M + 1) → R) := {y | y ≠ 0 ∧ ∀ P ∈ E, value2 θ y P = 0}

variable (G : ℕ → ℕ)

def importedProjectiveLevelWith : Prop := ∀ (g M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ImportedHeightTransferSite M)
  (f : Fin (X.n + 1) → X.K), Data2 g B e ![] → X.Size2 g → 0 < m → m ≤ g → (∃ j, aeval X.x (B j) ≠ 0) →
  (∀ i, X.CoordinateDomination B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises2 X.x y → Exceptional2 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count2 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def importedLogarithmicGeneralWith : Prop := ∀ (g M : ℕ) (X : ImportedHeightTransferSite M), M ≤ g → X.Size2 g → IsGeneralType2 ℚ X.K X.n →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises2 X.x y → Exceptional2 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def importedLogarithmicSpecialWith : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 →
  logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : ImportedHeightTransferSite M, 0 < X.n ∧ X.Size2 (G g) ∧
    Specialises2 X.x y ∧ (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ IsGeneralType2 ℚ X.K X.n

def importedLogarithmicHyperbolicWith : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)), M ≤ g →
  (∀ P ∈ E, ∃ a, IsForm2 g a P) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : F), Exceptional2 g ![θ] →
    ∀ y ∈ zerosAt2 θ E, (NoEntireCurve2 (zerosAt2 (σ θ) E) ∨ ∃ (s a : ℕ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ),
      IsForm2 s a h ∧ value2 θ y h ≠ 0 ∧ importedHyperbolicModulo (zerosAt2 (σ θ) E) {x | value2 (σ θ) x h = 0}) →
      logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def recursiveStep : Prop := importedProjectiveLevelWith fun g => ack 19 (g + 5)

def ImportedGeneralCase : Prop := importedLogarithmicGeneralWith fun g => ack 19 (g + 5)

def ImportedLogarithmicSpecialAck : Prop := importedLogarithmicSpecialWith fun g => ack 21 (g + 5)

def Hyperbolic2 : Prop := importedLogarithmicHyperbolicWith fun g => ack 21 (g + 6)

end ArithmeticCore.ProjectiveHeights2
