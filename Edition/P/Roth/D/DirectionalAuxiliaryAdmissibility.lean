/- Reading edition
Shows that for a weighted homogeneous integer binary form whose directional derivative is
coprime to its mod p reduction, the directional auxiliary linear polynomial is admissible
when a = b or lm = 0.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem is_weighted_homogeneous_reduce_polynomial {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (reducePolynomial p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [reducePolynomial, coeff_map, h0]

private theorem pderiv_isWeightedHomogeneous {w : Fin 2 → ℕ} {φ : BivariatePolynomial p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem C_mul_isWeightedHomogeneous {w : Fin 2 → ℕ} {φ : BivariatePolynomial p} {δ : ℕ} (c : ResidueFieldClosure p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem directional_derivative_isWeightedHomogeneous {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (reducedDirectionalDerivative p l m Φ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w := by
  have h0 := pderiv_isWeightedHomogeneous (is_weighted_homogeneous_reduce_polynomial (p := p) hΦ) 0
  have h1 := pderiv_isWeightedHomogeneous (is_weighted_homogeneous_reduce_polynomial (p := p) hΦ) 1
  have e0 : ArithmeticCore.Roth2.wt a b 0 = a := rfl
  have e1 : ArithmeticCore.Roth2.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (C_mul_isWeightedHomogeneous _ h0).add (C_mul_isWeightedHomogeneous _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : reducedDirectionalDerivative p 0 m Φ = C (algebraMap (ZMod p) (ResidueFieldClosure p) m) *
          pderiv 1 (reducePolynomial p Φ) := by simp [reducedDirectionalDerivative]
      rw [this]
      exact C_mul_isWeightedHomogeneous _ h1
    · refine ⟨δ - a, ?_⟩
      have : reducedDirectionalDerivative p l 0 Φ = C (algebraMap (ZMod p) (ResidueFieldClosure p) l) *
          pderiv 0 (reducePolynomial p Φ) := by simp [reducedDirectionalDerivative]
      rw [this]
      exact C_mul_isWeightedHomogeneous _ h0

private theorem directional_derivative_pow_char (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    reducedDirectionalDerivative p l m Φ ^ p = C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * pderiv 0 (reducePolynomial p Φ) ^ p +
      C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * pderiv 1 (reducePolynomial p Φ) ^ p := by
  haveI : CharP (ResidueFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueFieldClosure p)).injective p
  haveI : CharP (BivariatePolynomial p) p := charP_of_injective_algebraMap (algebraMap (ResidueFieldClosure p)
      (BivariatePolynomial p)).injective p
  rw [reducedDirectionalDerivative, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p)
      (ResidueFieldClosure p)),
    ← map_pow (algebraMap (ZMod p) (ResidueFieldClosure p)), ZMod.pow_card, ZMod.pow_card]

theorem directional_auxiliary_is_admissible (hSource5 : AuxiliaryLinearDerivativeIdentities) : DirectionalLinearAdmissibility := by
  intro p _ a b δ Φ l m hΦ hrel hab
  haveI : DecompositionMonoid (BivariatePolynomial p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BivariatePolynomial p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BivariatePolynomial p); exact inferInstance)
  obtain ⟨w, hw⟩ := directional_derivative_isWeightedHomogeneous (p := p) hΦ hab
  obtain ⟨g, hg⟩ := (hSource5 p a b δ Φ).2 hΦ l m
  refine ⟨reducedDirectionalDerivative p l m Φ ^ p,
    C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * (C (b : ResidueFieldClosure p) * X 1 ^ p * reducedFrobeniusQuotient p Φ) -
      C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * (C (a : ResidueFieldClosure p) * X 0 ^ p *
          reducedFrobeniusQuotient p Φ), g, p • w, ?_, hw.pow p,
    hrel.pow_left, hg⟩
  rw [directional_derivative_pow_char, directionalAuxiliaryLinear, firstAuxiliaryLinear, secondAuxiliaryLinear]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

end ArithmeticCore.Roth2.MonicPolynomialData
