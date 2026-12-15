/- Reading edition
Establishes criteria for descending invertible matrices to subrings and preserving
polynomial roots and nonvanishing leading coefficients under specialization.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace SmoothHypersurfaces2.SpecializationAndDescent
theorem size2 {Ω n : Type} [CommRing Ω] [Fintype n] [DecidableEq n] (A : Subring Ω) (g : GL n Ω) (h : ∀ i j, g.val i j ∈ A) (h' : ∀ i j, (g⁻¹).val i j ∈ A) :
    ∃ G : GL n A, G.val.map A.subtype = g.val := by
  have i : Function.Injective (A.subtype.mapMatrix (m := n)) := Matrix.map_injective A.subtype_injective
  exact ⟨⟨fun i j => ⟨_, h i j⟩, fun i j => ⟨_, h' i j⟩, i ((map_mul _ _ _).trans (g.mul_inv.trans (map_one _).symm)), i ((map_mul _ _ _).trans (g.inv_mul.trans (map_one _).symm))⟩, rfl⟩
theorem exists_specialized_polynomial_relation {K Ω F L ι κ : Type} [Field K] [CharZero K] [Field Ω] [Field F] [CharZero F] [Field L] [CharZero L] (j : K →+* Ω) (f : F →+* L) {x : ι → K} {y : ι → F} {τ : κ → K}
    {u₀ : MvPolynomial ι ℚ} {w : κ → MvPolynomial ι ℚ} {A : Subring Ω} (ψ : A →+* L) (hw : ∀ a, aeval x (w a) = aeval x u₀ * τ a) (u0 : aeval y u₀ ≠ 0) (hTauMem5 : ∀ a, j (τ a) ∈ A)
    (h : ∀ P : MvPolynomial ι ℚ, ∃ h : j (aeval x P) ∈ A, ψ ⟨_, h⟩ = f (aeval y P)) {Q : Polynomial (MvPolynomial κ ℚ)} (z : A) (hLeadNe10 : aeval τ Q.leadingCoeff ≠ 0)
    (hInvMem46 : j (aeval τ Q.leadingCoeff)⁻¹ ∈ A) (e : Q.eval₂ (j.comp (aeval τ : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom) z = 0) :
    aeval (fun a => f (aeval y (w a) / aeval y u₀)) Q.leadingCoeff ≠ 0 ∧ Q.eval₂ (aeval (fun a => f (aeval y (w a) / aeval y u₀)) : MvPolynomial κ ℚ →ₐ[ℚ] L).toRingHom (ψ z) = 0 := by
  choose m hm using h
  let φ : MvPolynomial κ ℚ →+* A := eval₂Hom (((j.comp (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom).codRestrict A m).comp C) fun a => ⟨_, hTauMem5 a⟩
  have e1 : A.subtype.comp φ = j.comp (aeval τ : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom := ringHom_ext' (RingHom.ext_rat _ _) fun a => by simp [φ]
  have e2 : ψ.comp φ = (aeval (fun a => f (aeval y (w a) / aeval y u₀)) : MvPolynomial κ ℚ →ₐ[ℚ] L).toRingHom := ringHom_ext' (RingHom.ext_rat _ _) fun a => by
    have : (⟨_, m (w a)⟩ : A) = ⟨_, hTauMem5 a⟩ * ⟨_, m u₀⟩ := Subtype.ext (by simp [hw, mul_comm])
    have := congrArg ψ this
    rw [map_mul, hm, hm] at this
    refine (congrArg ψ (eval₂Hom_X' _ _ a)).trans (Eq.trans ?_ (aeval_X _ a).symm)
    rw [map_div₀, this, mul_div_cancel_right₀ _ ((_root_.map_ne_zero f).2 u0)]
  refine ⟨fun o => ?_, ?_⟩
  · have : φ Q.leadingCoeff * ⟨_, hInvMem46⟩ = 1 := Subtype.ext ((congrArg (· * _) (RingHom.congr_fun e1 _)).trans ((map_mul j _ _).symm.trans ((congrArg j (mul_inv_cancel₀ hLeadNe10)).trans (map_one j))))
    have := congrArg ψ this
    rw [map_mul, map_one, show ψ (φ Q.leadingCoeff) = 0 from (RingHom.congr_fun e2 _).trans o, zero_mul] at this
    exact zero_ne_one this
  · rw [← e2, ← Polynomial.hom_eval₂, show Q.eval₂ φ z = 0 from A.subtype_injective (by rw [Polynomial.hom_eval₂, e1, map_zero]; exact e), map_zero]
theorem mono {a c : ℕ} {H : ℝ} (h : 1 ≤ H) (l : a ≤ c) : a * H ^ a ≤ c * H ^ c := by gcongr
theorem one2 {c : ℕ} {H : ℝ} (h : 1 ≤ H) (l : 1 ≤ c) : ((1 : ℕ) : ℝ) ≤ c * H ^ c := by simpa using one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 l) (one_le_pow₀ h)
theorem indexWeight {n d : ℕ} {α : Fin n →₀ ℕ} : α ∈ Finset.finsuppAntidiag Finset.univ d ↔ α.degree = d := by simp [Finsupp.degree_eq_sum]
end SmoothHypersurfaces2.SpecializationAndDescent
