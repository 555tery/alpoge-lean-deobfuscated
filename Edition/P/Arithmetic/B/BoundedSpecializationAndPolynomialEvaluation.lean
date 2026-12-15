/- Reading edition
Combines transcendence basis size and growth hypotheses with polynomial evaluation
identities and a double exponential estimate to derive a bounded specialization statement.
-/

import P.Arithmetic.E.ExplicitLogFormHeightBoundInputs
import P.Arithmetic.E.ExplicitGrowthAndCutoffReductions
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section
namespace ArithmeticCore.VarietyHeights
open StatementData MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.EffectiveTranscendence

namespace BoundedSpecialization

theorem eval2_optionEquivLeft {σ K : Type} [CommRing K] (z : σ → K) (v : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval z).toRingHom v = aeval (fun o : Option σ => o.elim v z) H := by
  have h : (Polynomial.eval₂RingHom (aeval z).toRingHom v).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim v z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem aeval_eval2_rename_inl {s n : ℕ} {A : Type} [CommRing A] (T : Fin n → Fin s) (p : MvPolynomial (Fin s) ℤ)
    (Q : Polynomial (MvPolynomial (Fin n) ℤ)) (w : Fin s → A) :
    aeval w (Q.eval₂ (rename T).toRingHom p) = Q.eval₂ (aeval (w ∘ T)).toRingHom (aeval w p) := by
  have h := Polynomial.hom_eval₂ Q (rename T).toRingHom (aeval w).toRingHom p
  rw [show (aeval w).toRingHom.comp (rename T).toRingHom = (aeval (w ∘ T)).toRingHom from
    RingHom.ext fun q => by simp [aeval_rename]] at h
  exact h

theorem tower_two_eq (x : ℕ) : expTower 2 x = 2 ^ 2 ^ x := rfl

theorem card_weightLevel_le_tower (g : ℕ) : card_weightLevel_sqrt_growth g g ≤ expTower 2 (10 ^ 6 * (g + 1)) := by
  have h0 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have h2 : g + 1 + 10 ^ 5 * (g + 1) ≤ 10 ^ 6 * (g + 1) := by
    have h3 : g + 1 + 10 ^ 5 * (g + 1) = (10 ^ 5 + 1) * (g + 1) := by ring
    rw [h3]
    exact Nat.mul_le_mul_right _ (by norm_num)
  rw [tower_two_eq, card_weightLevel_sqrt_growth]
  generalize 10 ^ 5 * (g + 1) = N at h2 ⊢
  generalize 10 ^ 6 * (g + 1) = M at h2 ⊢
  have h4 : (g + 1) * 2 ^ N ≤ 2 ^ M :=
    calc (g + 1) * 2 ^ N ≤ 2 ^ (g + 1) * 2 ^ N := Nat.mul_le_mul_right _ h0.le
      _ = 2 ^ (g + 1 + N) := (pow_add _ _ _).symm
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) h2
  calc (g + 2) ^ 2 ^ N ≤ (2 ^ (g + 1)) ^ 2 ^ N := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ ((g + 1) * 2 ^ N) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) h4

end BoundedSpecialization

open BoundedSpecialization in
theorem specialization_of_alg_size_and_growth (hS : ArithmeticCore.ProofSteps.TranscendenceBasisAlgSize) (hG :
    EffectiveTranscendence.ExplicitFieldSizeBounds) : BoundedSpecialization := by
  intro g K F _ _ _ n s x T p y hs hgen hind hx hp hpx hspec hpy
  classical
  have hT : Function.Injective T := hind.injective.of_comp
  have hn : n ≤ s := by simpa using Fintype.card_le_of_injective T hT
  have hbasis : IsTranscendenceBasis ℚ (x ∘ T) := (hS K n (x ∘ T)).1 g ⟨hind, hn.trans hs, s, hs, x, hx, hgen⟩
  have hFAux3 := hG g K n (x ∘ T) hbasis (hn.trans hs)
  obtain ⟨-, -, -, hC, -⟩ := polynomial_bound_properties2 (Fin s) (Fin s) g g p p
  have hBase4 : Bounded2 g (1 : MvPolynomial (Fin s) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  have hq : QuotOfSize2 g x (aeval x p) := ⟨p, 1, hp, hBase4, by simp, by simp⟩
  have hcard : Fintype.card (Fin s) ≤ (g + 2) ^ 2 := by
    rw [Fintype.card_fin]
    exact (hs.trans (Nat.le_add_right g 2)).trans (Nat.le_self_pow two_ne_zero _)
  obtain ⟨H, hHNonneg, hErrorBound, hHNonneg2⟩ := hFAux3.quot g (Fin s) x (aeval x p) hcard hx hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hInjOpt, -⟩ :=
    polynomial_bound_properties2 (Fin n) (Fin n) (card_weightLevel_sqrt_growth g g) (card_weightLevel_sqrt_growth g g) 0 0
  have hHPrimeNonneg : optionEquivLeft ℤ (Fin n) H ≠ 0 := fun h =>
    hHNonneg ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  have hNonneg6 : Bounded2 (card_weightLevel_sqrt_growth g g) (optionEquivLeft ℤ (Fin n) H).trailingCoeff := (hInjOpt H hErrorBound).2 _
  have hc0 : (optionEquivLeft ℤ (Fin n) H).trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp hHPrimeNonneg
  obtain ⟨Q, hQ⟩ : Polynomial.X ^ (optionEquivLeft ℤ (Fin n) H).natTrailingDegree ∣ optionEquivLeft ℤ (Fin n) H :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hQNonneg : Q.coeff 0 = (optionEquivLeft ℤ (Fin n) H).trailingCoeff := by
    have h := Polynomial.coeff_X_pow_mul Q (optionEquivLeft ℤ (Fin n) H).natTrailingDegree 0
    rw [zero_add, ← hQ] at h
    exact h.symm
  have hQx : Q.eval₂ (aeval (x ∘ T)).toRingHom (aeval x p) = 0 := by
    have h := (eval2_optionEquivLeft (x ∘ T) (aeval x p) H).trans hHNonneg2
    rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hpx)
  have hAevalY := hspec _ ((aeval_eval2_rename_inl T p Q x).trans hQx)
  rw [aeval_eval2_rename_inl, hpy, Polynomial.eval₂_at_zero] at hAevalY
  obtain ⟨hmono, -⟩ := polynomial_bound_properties2 (Fin n) (Fin n) (card_weightLevel_sqrt_growth g g) (expTower 2 (10 ^ 6 * (g + 1)))
    (optionEquivLeft ℤ (Fin n) H).trailingCoeff 0
  refine ⟨_, hc0, hmono (card_weightLevel_le_tower g) hNonneg6, ?_⟩
  rw [← hQNonneg]
  exact hAevalY

end ArithmeticCore.VarietyHeights
