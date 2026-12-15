/- Reading edition
Transfers polynomial vanishing to specialized roots by reducing modulo a minimal monic
relation and using algebraic independence to transfer coefficient vanishing.
-/

import P.Arithmetic.G.GenericPointStandardness

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Main7.SubstMap (subst)

namespace MonicRelationVanishingTransfer

theorem eval_params_vars_eq_aeval_subst {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : evaluationHom2 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evaluationHom2, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [evaluationHom2, subst] at hp ⊢ <;> rw [hp]

theorem eval_params_vars_eq_zero_of_independent {F γ ι K S : Type} [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
    (c : γ → F) {T : ι → K} (hT : AlgebraicIndependent F T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : evaluationHom2 (algebraMap F K ∘ c) T f = 0) : evaluationHom2 (algebraMap F S ∘ c) t f = 0 := by
  rw [eval_params_vars_eq_aeval_subst] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem eval_coeff_poly_eq_eval_mod_by_monic {γ ι R : Type} [CommRing R] (c : γ → R) (t : ι → R) (θ : R)
    (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h0 : evalCoeffPoly c t θ W = 0) :
    evalCoeffPoly c t θ P = evalCoeffPoly c t θ (P %ₘ W) := by
  conv_lhs => rw [← Polynomial.modByMonic_add_div P W]
  simp only [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

theorem eval_coeff_poly_eq_zero_of_coeff_eq_zero2 {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, evaluationHom2 c t (P.coeff k) = 0) : evalCoeffPoly c t θ P = 0 := by
  rw [evalCoeffPoly, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

end MonicRelationVanishingTransfer

open MonicRelationVanishingTransfer in
theorem monic_relation_vanishing_transfer : MonicRelationVanishingTransfer := by
  intro F γ ι K S _ _ _ _ _ c T Θ W P hT hW hThetaCondition hThetaAux hP t θ hθ
  have hR := hThetaCondition (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW)
    (by rw [← eval_coeff_poly_eq_eval_mod_by_monic _ _ _ W P hThetaAux]; exact hP)
  rw [eval_coeff_poly_eq_eval_mod_by_monic _ _ _ W P hθ]
  exact eval_coeff_poly_eq_zero_of_coeff_eq_zero2 _ _ _ _ fun k => eval_params_vars_eq_zero_of_independent c hT t (hR k)

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
