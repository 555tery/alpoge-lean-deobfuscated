/- Reading edition
Defines number field height bounds for cone data, bounded extension lifts of scaled theta
coordinates, and invariance of relative logarithmic height under compatible projective
identifications.
-/

module
public import P.AbelianHeights.T.ThetaConeRegularityStatement

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Height Module

namespace Cone

variable (𝒞 : Cone)

def combineConeCoordinates {L L' : Type} [Field L] [Field L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (t a)) y

def NormalizedHeightBound2 (g e d : ℕ) (ε : ℝ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
    finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) → (∃ α, aeval (𝒞.combineConeCoordinates t y) (𝒞.Δ α) ≠ 0) →
      t ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          err (Real.log |(discr L : ℝ)| / finrank ℚ L) (Real.log |(discr L' : ℝ)|)

end Cone

def ConeHeightBoundWithDiscriminant : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.WittLiftProperty g e b → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ,
    𝒞.NormalizedHeightBound2 g e d ε fun D _ => g * D + C

def BoundedDegreeThetaConeLift : Prop :=
  ∀ (𝒞 : Cone) (g M : ℕ), 𝒞.HasThetaFrameRealization g M → ∃ D : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    (∃ f, thetaFrameDeterminant M τ f ≠ 0) →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
        (thetaEquiv : 𝒞.θ ≃ ThetaCharacteristic g M) (frameEquiv : 𝒞.Φ ≃ Frame g M) (y' : 𝒞.η → L') (κ : ℂ),
        i'.comp (algebraMap L L') = i ∧ finrank L L' ≤ D ∧ κ ≠ 0 ∧ y ≠ 0 ∧
        (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates (y ∘ thetaEquiv) y') G = 0) ∧
        (∃ α, aeval (𝒞.combineConeCoordinates (y ∘ thetaEquiv) y') (𝒞.Δ α) ≠ 0) ∧
        ∀ f, i' (aeval (𝒞.combineConeCoordinates (y ∘ thetaEquiv) y') (𝒞.W f)) = κ * thetaFrameDeterminant M τ (frameEquiv f)

def RelativeLogHeightProjectiveInvariance : Prop :=
  ∀ (L L₁ L₂ ι ι' : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁]
    [Field L₂] [NumberField L₂] [Algebra L L₂] [Finite ι] [Finite ι'] (i₁ : L₁ →+* ℂ)
    (i₂ : L₂ →+* ℂ) (e : ι ≃ ι') (w₁ : ι → L₁) (w₂ : ι' → L₂) (κ : ℂ),
    i₁.comp (algebraMap L L₁) = i₂.comp (algebraMap L L₂) → κ ≠ 0 →
    (∀ j, i₁ (w₁ j) = κ * i₂ (w₂ (e j))) → relativeLogHeight3 L w₁ = relativeLogHeight3 L w₂

end ArithmeticCore.AbelianHeights2
