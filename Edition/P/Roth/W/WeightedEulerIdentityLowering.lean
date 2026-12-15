/- Reading edition
States the weighted Euler identity a·x0∂0f + b·x1∂1f = δ·f and applies the lowest Witt
coordinate map to its Frobenius twisted form to derive a further identity.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem weighted_euler_identity {R : Type*} [CommRing R] (a b δ : ℕ) (f : MvPolynomial (Fin 2) R)
    (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) δ) :
    (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 f + (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 f =
      (δ : MvPolynomial (Fin 2) R) * f := by
  have key : ∀ m ∈ f.support,
      (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 (monomial m (f.coeff m)) +
        (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 (monomial m (f.coeff m)) =
      (δ : MvPolynomial (Fin 2) R) * monomial m (f.coeff m) := by
    intro m hm
    have hw : Finsupp.weight (ArithmeticCore.Roth2.wt a b) m = δ := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [ArithmeticCore.Roth2.wt, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hw
    rw [mul_assoc, mul_assoc, X_mul_pderiv_monomial, X_mul_pderiv_monomial, nsmul_eq_mul, nsmul_eq_mul, ← hw]
    push_cast
    ring
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key

theorem weighted_euler_identity_pow_prime (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (hΨ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Ψ δ) :
    (a : BivariatePolynomial p) * X 0 ^ p * pderiv 0 (reducePolynomial p Ψ) ^ p + (b : BivariatePolynomial p) *
        X 1 ^ p * pderiv 1 (reducePolynomial p Ψ) ^ p =
      (δ : BivariatePolynomial p) * reducePolynomial p Ψ ^ p := by
  haveI : CharP (ResidueFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueFieldClosure p)).injective p
  haveI : CharP (BivariatePolynomial p) p := charP_of_injective_algebraMap (algebraMap (ResidueFieldClosure p)
      (BivariatePolynomial p)).injective p
  have hn : ∀ n : ℕ, (n : BivariatePolynomial p) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hf : (reducePolynomial p Ψ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) δ := by
    intro d hd
    apply hΨ
    intro h0
    apply hd
    rw [reducePolynomial, coeff_map, h0, map_zero]
  calc (a : BivariatePolynomial p) * X 0 ^ p * pderiv 0 (reducePolynomial p Ψ) ^ p + (b : BivariatePolynomial p) *
      X 1 ^ p * pderiv 1 (reducePolynomial p Ψ) ^ p
      = ((a : BivariatePolynomial p) * X 0 * pderiv 0 (reducePolynomial p Ψ) + (b : BivariatePolynomial p) *
          X 1 * pderiv 1 (reducePolynomial p Ψ)) ^ p := by
        rw [add_pow_char, mul_pow, mul_pow, mul_pow, mul_pow, hn, hn]
    _ = ((δ : BivariatePolynomial p) * reducePolynomial p Ψ) ^ p := by rw [weighted_euler_identity a b δ _ hf]
    _ = (δ : BivariatePolynomial p) * reducePolynomial p Ψ ^ p := by rw [mul_pow, hn]

theorem lo_X (p : ℕ) [Fact p.Prime] (i : Fin 2) : lo p (X i) = X (depthTwoCoordIdx i 0) := by
  simp [lo]

theorem lowered_euler_identity (hInitial16 : FirstWittCoordinateFormula) (hModel7 : SecondWittCoordinateFormula) :
    AuxiliaryLinearWittIdentities := by
  intro p _ a b δ Ψ hΨ
  have hE := congrArg (lo p) (weighted_euler_identity_pow_prime p a b δ Ψ hΨ)
  simp only [map_add, map_mul, map_pow, map_natCast, lo_X] at hE
  rw [hModel7 p Ψ, hInitial16 p Ψ]
  simp only [copyIndex, firstAuxiliaryLinear, secondAuxiliaryLinear, weightedWittMinor, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_natCast, Polynomial.eval₂_C, Polynomial.eval₂_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, map_pow, map_natCast, lo_X]
  constructor
  · linear_combination (-(X (depthTwoCoordIdx 1 1) : CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo)) * hE
  · linear_combination (-(X (depthTwoCoordIdx 0 1) : CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo)) * hE

end ArithmeticCore.Roth2.MonicPolynomialData
