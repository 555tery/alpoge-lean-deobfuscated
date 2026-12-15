/- Reading edition
Defines height bound statements for log general type sites, specialisations, and
hyperbolic cones, together with their explicit Ackermann function bounds.
-/

import P.Arithmetic.V.VolumeAndHyperbolicHeightStatements
import P.Hyperbolicity.L.LogPluriformsAndArithmeticFiniteness

noncomputable section

namespace ArithmeticCore.DoubleExpInput

open MvPolynomial NumberField Module Height V.SchemeSetting2 V.Vojta HeightTransfer2 Hyperbolic2 Brody2

def LogGeneral2 {M r : ℕ} (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ) : Prop :=
  Log2.IsLogGeneralType2 (fun j => map (algebraMap ℤ ℚ) (B j)) e X.x X.n

variable (G : ℕ → ℕ)

def importedLogarithmicGeneralWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : ImportedHeightTransferSite M),
  Data2 g B (fun _ => e) ![] → X.Size2 g → (∃ j, aeval X.x (B j) ≠ 0) → LogGeneral2 X B e →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises2 X.x y → Exceptional2 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count2 B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def importedLogarithmicSpecialWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), Data2 g B (fun _ => e) ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * count2 B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : ImportedHeightTransferSite M, 0 < X.n ∧ X.Size2 (G g) ∧ Specialises2 X.x y ∧
        (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ LogGeneral2 X B e

def importedLogarithmicHyperbolicWith : Prop := ∀ (g M r s e a' t : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ), M + r ≤ g →
  (∀ i, IsForm2 g (a i) (E i)) → (∀ j, IsForm2 g e (B j)) → IsForm2 t a' h →
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F), Exceptional2 g ![(θ : F)] →
    importedHyperbolicModulo (cone2 (σ θ) E B) {x | value2 (σ θ) x h = 0} → ∀ y ∈ cone2 (θ : F) E B, value2 (θ : F) y h ≠ 0 →
      logHeight y ≤ G g * boundary2 (θ : F) B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ImportedGeneralCase : Prop := importedLogarithmicGeneralWith fun g => ack 19 (g + 5)

def ImportedLogarithmicSpecialAck : Prop := importedLogarithmicSpecialWith fun g => ack 21 (g + 5)

def Hyperbolic2 : Prop := importedLogarithmicHyperbolicWith fun g => ack 21 (g + 5)

end ArithmeticCore.DoubleExpInput
