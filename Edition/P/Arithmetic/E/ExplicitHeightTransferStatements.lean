/- Reading edition
Defines height transfer sites, divisorial section conditions and two height inequalities
with an explicit computable bound formulated using iterated growth functions.
-/

import P.Vojta.P.ProjectiveModelsAndGeneralType
import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

noncomputable section

namespace ArithmeticCore.HeightTransfer2

open MvPolynomial NumberField Module Height IsDedekindDomain V.SchemeSetting2 V.Vojta

structure ImportedHeightTransferSite (M : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  x : Fin (M + 1) → K
  T : Fin n → Fin (M + 1)
  D : Basis (Fin n) K (Derivation ℚ K K)
  one : x 0 = 1
  top : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  basis : IsTranscendenceBasis ℚ (x ∘ T)
  dual : ∀ i j, D i (x (T j)) = if i = j then 1 else 0

attribute [instance] ImportedHeightTransferSite.field ImportedHeightTransferSite.charZero

variable {M r : ℕ}

def ImportedHeightTransferSite.Size2 (X : ImportedHeightTransferSite M) (g : ℕ) : Prop := ∀ b, AlgOfSize2 g (X.x ∘ X.T) (X.x b)

def ImportedHeightTransferSite.determinantValue (X : ImportedHeightTransferSite M) (u : Fin X.n → X.K) : X.K :=
    (Matrix.of fun i j => X.D j (u i) / u i).det

def ImportedHeightTransferSite.CoordinateDomination (X : ImportedHeightTransferSite M) (B : Fin r →
    MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (f : X.K) : Prop :=
  ∀ (O : ValuationSubring X.K) (b : Fin (M + 1)), IsDivisorial2 ℚ X.n O → X.x b ≠ 0 → (∀ i, X.x i / X.x b ∈ O) →
    ∃ u : Fin X.n → X.K, X.determinantValue u ≠ 0 ∧ f / (X.x b ^ k * X.determinantValue u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) → ∀ l, O.valuation (u l) = 1)

def count2 (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {F : Type} [Field F] [NumberField F]
    (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (aeval y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

def Data2 (g : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {N : ℕ}
    (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) : Prop :=
  M + r + N ≤ g ∧ (∀ j, (B j).IsHomogeneous (e j) ∧ Bounded2 g (B j)) ∧ ∀ i, Bounded2 g (p i)

variable (G : ℕ → ℕ)

def ExceptionalHeightInequality : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ImportedHeightTransferSite M) (q : X.K), Data2 g B e p → X.Size2 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.CoordinateDomination B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises2 X.x y →
    Exceptional2 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (count2 B e y + Real.log |(discr F : ℝ)|) + (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def GlobalHeightInequality : Prop := ∀ (g M r N : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (α β : ℝ), Data2 g B e p → 0 ≤ α → 0 ≤ β →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : ImportedHeightTransferSite M, 0 < X.n → Specialises2 X.x y → (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      ∃ (j m k : ℕ) (q : X.K), 0 < j ∧ j + m + k ≤ g ∧ m ≤ α * j ∧ k ≤ β * j ∧ q ≠ 0 ∧
        ∀ i, X.CoordinateDomination B m k (aeval X.x (p i) ^ j * q)) →
    logHeight (fun i => aeval y (p i)) ≤
      α * (count2 B e y + Real.log |(discr F : ℝ)|) + (β + 1 / (g + 1)) * logHeight y + G (g + finrank ℚ F)

def const : ℕ → ℕ := jump2^[24] fun b => ack (4 * b + 21) (b + 5)

def ExplicitInequalities2 : Prop := Computable const ∧ ExceptionalHeightInequality const ∧ GlobalHeightInequality const

end ArithmeticCore.HeightTransfer2
