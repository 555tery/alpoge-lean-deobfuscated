/- Reading edition
Encodes Gaussian ray agreements injectively in a finite product and bounds its cardinality
using integer intervals and a factorial estimate for equivalences.
-/

import P.Arithmetic.T.TransferCertificateBoundPrerequisites

namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open ArithmeticCore.One
open Fintype (card)

namespace AdmissibleFiniteness

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def agreementData (κ : GaussianRayAgreement σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem agreement_data_injective : Function.Injective (agreementData : GaussianRayAgreement σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [agreementData, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def boundedAgreementData (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem agreement_data_mem_of_admissible {W : ℕ} {κ : GaussianRayAgreement σ s s' r} (h : κ.IsAdmissible12 W) :
    agreementData κ ∈ boundedAgreementData σ s s' r W := by
  simp only [boundedAgreementData, agreementData, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset, Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega

theorem card_equiv_le_factorial : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem card_bounded_agreement_data_le (W : ℕ) : (boundedAgreementData σ s s' r W).card ≤ agreementCountBound (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have hCardIcc : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card = (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, hCardIcc, Finset.prod_const, Finset.card_univ, hN]
  simp only [boundedAgreementData, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := card_equiv_le_factorial (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold agreementCountBound
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end AdmissibleFiniteness

open AdmissibleFiniteness in
theorem admissible_finite_and_card_le : AdmissibleFiniteness := by
  intro σ _ _ s s' r W
  have hsub : agreementData '' {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W} ⊆ ↑(boundedAgreementData σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact agreement_data_mem_of_admissible hκ
  have hinj : Set.InjOn agreementData {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W} := agreement_data_injective.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (agreementData '' {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W}).ncard ≤
      (↑(boundedAgreementData σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (boundedAgreementData σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ agreementCountBound (card σ + r) s' W := card_bounded_agreement_data_le W

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
