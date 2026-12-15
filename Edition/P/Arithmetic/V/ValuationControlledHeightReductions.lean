/- Reading edition
Defines chart and boundary conditions, valuation bounds for functions with algebraically
independent ratios, and implications connecting pluriform evaluation, ordered levels,
specialisation, and hyperbolic heights.
-/

import P.Arithmetic.L.LogGeneralTypeHeightStatements
import P.Vojta.G.GeneralTypeDegeneracyStatements

noncomputable section

namespace ArithmeticCore.DoubleExpInput

open MvPolynomial NumberField Module Height V.SchemeSetting2 V.Vojta HeightTransfer2 Hyperbolic2 Brody2

variable {M r : ℕ}

def IsValuationChart (X : ImportedHeightTransferSite M) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) ∧ X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O

def IsAdapted (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1

def HasVolumeControlledRatios (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : Prop := ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K),
  (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) ∧ ∀ i O b, IsValuationChart X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation (f i) ≤ O.valuation (X.determinantValue u) ^ m ∧ (IsAdapted X B O b → ∀ l, O.valuation (u l) = 1)

def VolumeControlFromLogGeneralType : Prop := ∀ (M r N s d : ℕ) (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (k : Type) [Field k]
  [NumberField k] [Algebra k X.K] (g : Fin s → MvPolynomial (Fin N) k) (x : Fin N → X.K), 0 < X.n →
  Log2.IsLogGeneralType2 g d x X.n → (∀ O b, IsValuationChart X O b → IsAdapted X B O b → Log2.OffBoundary2 g d x O) → HasVolumeControlledRatios X B

def VolumeControlFromPluriForms : Prop := PluriFormEvaluation → VolumeControlFromLogGeneralType

def VolumeControlForHomogeneousSites : Prop := VolumeControlFromLogGeneralType → ∀ (M r e : ℕ) (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), 0 < X.n →
  (∀ j, (B j).IsHomogeneous e) → LogGeneral2 X B e → HasVolumeControlledRatios X B

def OrderedLevels (m₀ : ℕ → ℕ) : Prop := ∀ (M r : ℕ) (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  0 < X.n → (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → HasVolumeControlledRatios X B →
    ∃ f : Fin (X.n + 1) → X.K, (∀ i, X.CoordinateDomination B (m₀ X.n) 0 (f i)) ∧
      AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def finiteFamilyBounds (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  Data2 g B e ![] → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * count2 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : ImportedHeightTransferSite M, 0 < X.n ∧ X.Size2 (G g) ∧ Specialises2 X.x y ∧
        (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ HasVolumeControlledRatios X B

def HyperbolicHeightReduction2 : Prop := TrdegOverRational → Log2.ValuativeFormsOfChainSeparation → VolumeControlFromLogGeneralType →
  ∀ G G', Lift G G' → finiteFamilyBounds G → importedLogarithmicHyperbolicWith G'

end ArithmeticCore.DoubleExpInput
