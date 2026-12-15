/- Reading edition
Defines theta functions with real characteristics and states, as propositions, Fourier,
Poisson, inversion, translation, unimodular and congruence transformation laws for theta
constants and frame determinants, plus implications chaining them.
-/

module
public import P.AbelianHeights.W.WeightedThetaAnalyticStatements
public import P.AbelianHeights.G.GaussianThetaTailEstimates
public import P.AbelianHeights.T.ThetaProductSurjectivityStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def thetaRealCharacteristic (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ
      fun j => (n j : ℂ) + α j) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)))

def thetaFrameCoordinates (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ThetaCharacteristic g M ⊕ Frame g M → ℂ :=
  Sum.elim (thetaConstant M τ) (thetaFrameDeterminant M τ)

def thetaFrameWeight (g M : ℕ) : ThetaCharacteristic g M ⊕ Frame g M → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => thetaFrameExponent g)

def gaussianFourierIdentity : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ ξ : Fin g → ℝ,
      ∫ x : Fin g → ℝ, exp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (ξ j : ℂ))) =
        h⁻¹ * exp (-(Real.pi * I * ((fun j => (ξ j : ℂ)) ⬝ᵥ τ⁻¹ *ᵥ fun j => (ξ j : ℂ))))

def thetaPoissonSummation : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → ∀ α β : Fin g → ℝ,
    thetaRealCharacteristic τ α β = ∑' m : Fin g → ℤ, ∫ x : Fin g → ℝ,
      exp (Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + α j) +
        2 * Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) -
        2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))

def thetaInversionFormula : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ α β : Fin g → ℝ, thetaRealCharacteristic (-τ⁻¹) α β =
      h * exp (2 * Real.pi * I * (α ⬝ᵥ β : ℝ)) * thetaRealCharacteristic τ β (-α)

def thetaTranslationFormula : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → ∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm →
    ∀ α β : Fin g → ℝ, thetaRealCharacteristic (τ + B.map (Int.cast : ℤ → ℂ)) α β =
      exp (-(Real.pi * I * ((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ) +
          (α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))) *
        thetaRealCharacteristic τ α (β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2)

def thetaUnimodularFormula : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → ∀ U : Matrix (Fin g) (Fin g) ℤ,
    IsUnit U.det → ∀ α β : Fin g → ℝ,
      thetaRealCharacteristic (U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ) α β =
        thetaRealCharacteristic τ ((U.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ α) ((U.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ β)

def thetaCharacteristicShifts : Prop :=
  ∀ g : ℕ, (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) (k : Fin g → ℤ),
      thetaRealCharacteristic τ (α + fun j => (k j : ℝ)) β = thetaRealCharacteristic τ α β ∧
        thetaRealCharacteristic τ α (β + fun j => (k j : ℝ)) =
          exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * thetaRealCharacteristic τ α β) ∧
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ), thetaRealCharacteristic τ (-α) (-β) = thetaRealCharacteristic τ α β) ∧
    ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M),
      thetaConstant M τ c =
        thetaRealCharacteristic τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M)

def symplecticGeneratorsClosure : Prop :=
  ∀ g : ℕ, Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} = ⊤

def thetaConstantTransformation : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
          ∀ c, thetaConstant M (symplecticAction2 γ τ) c = h * ζ c * thetaConstant M τ (σ c)

def thetaFrameTransformation : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
          (∀ c, thetaConstant M (symplecticAction2 γ τ) c = h * ζ c * thetaConstant M τ (σ c)) ∧
          ∀ f : Frame g M, thetaFrameDeterminant M (symplecticAction2 γ τ) f =
            h ^ thetaFrameExponent g * (∏ s, ζ (f s)) * thetaFrameDeterminant M τ (fun s => σ (f s))

def thetaCongruenceInvariance : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        sourceSiegel (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧ ∀ c : ThetaCharacteristic g M,
          thetaConstant M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c = κ * thetaConstant M τ c

def thetaFrameCongruenceInvariance : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        sourceSiegel (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
          (∀ c : ThetaCharacteristic g M,
            thetaConstant M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c =
              κ * thetaConstant M τ c) ∧
          ∀ f : Frame g M, thetaFrameDeterminant M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) f =
            κ ^ thetaFrameExponent g * thetaFrameDeterminant M τ f

def weightedComponentsVanish : Prop :=
  ∀ g M : ℕ, 1 ≤ g → 2 ∣ M → 0 < M → ∀ G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ,
    (∀ τ, sourceSiegel τ → aeval (thetaFrameCoordinates M τ) G = 0) →
      ∀ m τ, sourceSiegel τ →
        aeval (thetaFrameCoordinates M τ) (weightedHomogeneousComponent (thetaFrameWeight g M) m G) = 0

def thetaConstantNonvanishing : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∃ c : ThetaCharacteristic g M, thetaConstant M τ c ≠ 0

def frameThetaConstantBound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ K : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ f : Frame g M,
      ∃ c : ThetaCharacteristic g M, ‖thetaFrameDeterminant M τ f‖ ≤ K * ‖thetaConstant M τ c‖ ^ thetaFrameExponent g

def inversionFromPoisson : Prop := gaussianFourierIdentity → thetaPoissonSummation → thetaInversionFormula

def transformationFromGenerators : Prop :=
  thetaInversionFormula → thetaTranslationFormula → thetaUnimodularFormula → thetaCharacteristicShifts →
    symplecticGeneratorsClosure → symplecticActionWellDefined2 → thetaConstantTransformation

def frameTransformationFromConstants : Prop :=
  thetaConstantTransformation → weightedThetaDifferentiability → thetaWeightedSeriesIdentities → symplecticActionWellDefined2 →
    thetaConstantNonvanishing → thetaFrameTransformation

def congruenceFromFormulas : Prop :=
  thetaInversionFormula → thetaTranslationFormula → thetaCharacteristicShifts → thetaCongruenceInvariance

def frameCongruenceFromConstants : Prop :=
  thetaCongruenceInvariance → weightedThetaDifferentiability → thetaWeightedSeriesIdentities → thetaConstantNonvanishing →
    thetaFrameCongruenceInvariance

def componentsVanishFromCongruence : Prop := thetaFrameCongruenceInvariance → weightedComponentsVanish

def frameBoundFromReduction : Prop :=
  thetaFrameTransformation → symplecticActionWellDefined2 → siegelReductionExists → PolynomialThetaTailBound →
    thetaWeightedSeriesIdentities → frameThetaConstantBound

end ArithmeticCore.AbelianHeights2
