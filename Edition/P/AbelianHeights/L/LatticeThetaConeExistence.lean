/- Reading edition
Constructs, for genus at least two and sufficiently divisible level, a lattice theta cone
with regular functions and affine centres, given cones satisfying an auxiliary property
that implies them.
-/

module
public import P.AbelianHeights.T.ThetaConeRegularityStatement

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem exists_lattice_theta_cone_with_centers (P : Cone → ℕ → ℕ → ℕ → Prop)
    (hcone : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.HasThetaFrameRealization g M ∧ P 𝒞 g (g * thetaFrameExponent g - 2) b)
    (hConclusion12 : ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → P 𝒞 g e b → 𝒞.WittLiftProperty g e b) : thetaConeExistenceStatement := by
  intro g hg
  obtain ⟨M₀, hM5, h⟩ := hcone g hg
  refine ⟨M₀, hM5, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, b, hθ, hP⟩ := h M hM hdvd
  exact ⟨𝒞, b, hθ, hConclusion12 𝒞 g _ b (by omega) hP⟩

end ArithmeticCore.AbelianHeights2
