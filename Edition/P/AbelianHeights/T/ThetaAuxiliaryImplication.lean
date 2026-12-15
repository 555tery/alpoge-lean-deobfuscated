/- Reading edition
Shows a polynomial vanishing on all theta values lies in the theta relation ideal, and
uses it to derive the auxiliary statement implication at level two.
-/

module
public import P.AbelianHeights.T.ThetaReductionImplications

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private lemma mem_theta_ideal_of_vanishing {g M : ℕ}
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

theorem auxiliary_statement_implication_holds : auxiliaryStatementImplication := by
  intro hBase g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := hBase g M (Nat.le_of_dvd hM hdvd)
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (mem_theta_ideal_of_vanishing hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [thetaVector] using congrFun hz c

end ArithmeticCore.AbelianHeights2
