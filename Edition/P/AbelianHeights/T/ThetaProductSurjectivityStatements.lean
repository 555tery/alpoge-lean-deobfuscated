/- Reading edition
States propositions on symplectic action, Minkowski and Siegel reduction, theta bases,
addition formulas and Gaussian tail domination, with implications yielding that products
of level a and level b theta functions span level a + b.
-/

module
public import P.AbelianHeights.T.ThetaFunctionsAndSymplecticAction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

def thetaProductSurjectivity : Prop :=
  ∀ g : ℕ, ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ F : (Fin g → ℂ) → ℂ, isThetaFunctionOfLevel (a + b) τ F → F ∈ productSpan2 a b τ

def coneFromIdealWithMonomial : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (thetaConstantVanishingIdeal g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧ eval x (characteristicMonomial T) ≠ 0) →
        x ∈ thetaConstantCone g M

def completeSystemMonomialNonzero : Prop :=
  ∀ g M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧ eval (thetaConstantVector M τ) (characteristicMonomial T) ≠ 0

def frameNonvanishing : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0

def symplecticActionWellDefined2 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      IsUnit (symplecticDenominator γ τ).det ∧ sourceSiegel (symplecticAction2 γ τ) ∧
        ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
          symplecticAction2 (γ' * γ) τ = symplecticAction2 γ' (symplecticAction2 γ τ)

def minkowskiReductionExists : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def maxImDetAttained : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
      ((symplecticAction2 γ' τ).map Complex.im).det ≤ ((symplecticAction2 γ τ).map Complex.im).det

def siegelReductionExists : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, isMinkowskiReduced c (symplecticAction2 γ τ)

def reductionFromMinkowski : Prop :=
  symplecticActionWellDefined2 → minkowskiReductionExists → maxImDetAttained → siegelReductionExists

def thetaCharacteristicIsTheta : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → sourceSiegel τ →
    ∀ u : Fin g → ℤ, isThetaFunctionOfLevel a τ (thetaWithCharacteristic a τ u)

def thetaFunctionsSpannedByBasis2 : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → sourceSiegel τ →
    ∀ f : (Fin g → ℂ) → ℂ, isThetaFunctionOfLevel a τ f → f ∈ Submodule.span ℂ (Set.range (thetaWithCharacteristic a τ))

def thetaProductAdditionFormula : Prop :=
  ∀ (g a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → 0 < b → sourceSiegel τ →
    ∀ (u v : Fin g → ℤ) (z : Fin g → ℂ),
      thetaWithCharacteristic a τ u z * thetaWithCharacteristic b τ v z =
        ∑' d : Fin g → ℤ, productThetaGaussianTerm a b τ u v d * thetaWithCharacteristic (a + b) τ (u + v + (a : ℤ) • d) z

def reducedGaussianTailDomination : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    isMinkowskiReduced c τ → ∀ κ : ℝ, K ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def reducedThetaProductSurjectivity : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      ∀ F : (Fin g → ℂ) → ℂ, isThetaFunctionOfLevel (a + b) τ F → F ∈ productSpan2 a b τ

def reducedSurjectivityFromBasis : Prop :=
  thetaCharacteristicIsTheta → thetaFunctionsSpannedByBasis2 → thetaProductAdditionFormula → reducedGaussianTailDomination → reducedThetaProductSurjectivity

def thetaLevelTransformation : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ), IsUnit A.det ∧
        ∀ a : ℕ, 0 < a → ∀ f : (Fin g → ℂ) → ℂ,
          isThetaFunctionOfLevel a (symplecticAction2 γ τ) f ↔
            isThetaFunctionOfLevel a τ (fun z => exp (a * q z) * f (A *ᵥ z + ε))

def surjectivityFromReduction : Prop :=
  symplecticActionWellDefined2 → siegelReductionExists → reducedThetaProductSurjectivity → thetaLevelTransformation →
    thetaProductSurjectivity

end ArithmeticCore.AbelianHeights2
