/- Reading edition
Defines formal theta series and explicit bounds, then formulates criteria for membership
in the theta constant locus, finite coefficient testing and compatibility across field
embeddings.
-/

import P.AdditionalResults.M.MathlibPairedImportEntry
import P.Periods.S.SiegelReductionDefinitions
import P.Periods.T.ThetaJetCoordinateHeightParameters

namespace PeriodLatticeRealization

open Transcendence.K ArithmeticCore.AbelianHeights2 MvPolynomial HeightConstants

def thetaNullLocus (g M : ℕ) : Set (ThetaCharacteristic g M → ℂ) :=
  {p | ∃ τ, sourceSiegel τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • thetaConstant M τ}

def thetaLocusComplexityBound (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

noncomputable def formalThetaConstant {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K) (b : ThetaCharacteristic g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def ThetaLocusHomogeneousCriterion : Prop := ∀ g M : ℕ, reductionConstant g ≤ M → 4 ∣ M → ∀ p : ThetaCharacteristic g M → ℂ, p ∈ thetaNullLocus g M ↔
  (∃ χ, IsCharacteristicCover2 χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (algebraic_dependence_degree (thetaLocusComplexityBound g M)) →
    (∀ q ∈ thetaNullLocus g M, eval q G = 0) → eval p G = 0

def ThetaRelationCoefficientCriterion : Prop := ∀ g M : ℕ, reductionConstant g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (ThetaCharacteristic g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ thetaNullLocus g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ, d.degree ≤ thetaLocusComplexityBound g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (formalThetaConstant M (ex (2 / M ^ 2))) G) = 0)

def ThetaLocusEmbeddingCompatibility : Prop := ∀ g M : ℕ, reductionConstant g ≤ M → 4 ∣ M → ∀ (K : Type) [Field K] (i s : K →+* ℂ),
  (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → ∃ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ),
    (∀ c, ε c ^ M = 1) ∧ ∀ y : ThetaCharacteristic g M → K, i ∘ y ∈ thetaNullLocus g M →
      ∃ q ∈ thetaNullLocus g M, ∀ c, s (y c) = ε c * q (σ c)

def _root_.HeightConstants.System.ProperOnDominantCoords {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) → ξ ∈ K

end PeriodLatticeRealization
