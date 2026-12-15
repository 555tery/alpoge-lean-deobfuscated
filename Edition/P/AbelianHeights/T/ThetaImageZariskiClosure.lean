/- Reading edition
States that the theta map image is projectively closed under homogeneous relations, shows
vanishing polynomials lie in the theta ideal, and derives a theta relation statement from
closedness.
-/

module
public import P.AbelianHeights.T.ThetaReductionImplications

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

def thetaImageProjectiveClosed : Prop :=
  ∀ g N : ℕ, 0 < N → 2 ∣ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ y : ThetaCharacteristic g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (ThetaCharacteristic g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (thetaVector N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • thetaVector N τ z

theorem mem_thetaIdeal_of_vanishing {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (ThetaCharacteristic g M) ℂ}
    (hG : ∀ z, eval (thetaVector M τ z) G = 0) :
    G ∈ thetaRelationIdeal ℂ (RingHom.id ℂ) τ M := by
  rw [thetaRelationIdeal, RingHom.mem_ker]
  funext z
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => thetaSeries M τ z c) G
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ := by
    ext; rfl
  rw [hc] at h
  simpa [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval, thetaVector, Function.comp_def] using
    h.trans (hG z)

theorem theta_relations_of_closed_image (hMain34 : thetaImageProjectiveClosed) : idealZerosAreThetaPoints := by
  intro g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := hMain34 g M hM hdvd
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (mem_thetaIdeal_of_vanishing hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [thetaVector] using congrFun hz c

end ArithmeticCore.AbelianHeights2
