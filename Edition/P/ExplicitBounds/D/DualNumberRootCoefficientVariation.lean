/- Reading edition
Expands products with square-zero perturbations and identifies the first-order changes in
polynomial evaluations and coefficients determined by varying roots.
-/

import P.Vojta.R.RootVariationAndRigidityEstimates

section

namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace Interpolation
open ArithmeticCore.V.ArithmeticRigidity.Interpolation
namespace DualNumberEvaluationIdentities
open MvPolynomial TrivSqZeroExt

theorem aeval_dual_valuation {ι A : Type} [CommRing A] [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ) :
    aeval (Interpolation.dualValuation y v) f = inl (aeval y f) + inr (segmentPoint y v f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C n =>
    ext <;> simp [segmentPoint]
  | add f g hf hg =>
    rw [map_add, hf, hg]
    ext <;> simp [segmentPoint, Finset.sum_add_distrib, mul_add]
  | mul_X f i hf =>
    have hs : segmentPoint y v (f * X i) = segmentPoint y v f * y i + v i * aeval y f := by
      have hx : ∀ x, v x * aeval y (pderiv x (f * X i)) =
          v x * aeval y (pderiv x f) * y i + if x = i then v i * aeval y f else 0 := by
        intro x
        rw [Derivation.leibniz, pderiv_X]
        by_cases h : x = i
        · subst h
          simp
          try ring
        · simp [Ne.symm h, h]
          try ring
      unfold segmentPoint
      rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ← Finset.sum_mul]
      simp
    rw [map_mul, hf, aeval_X]
    ext <;> simp [hs, Interpolation.dualValuation] <;> ring

theorem prod_add_sq_zero_mul {ι R : Type} [CommRing R] [DecidableEq ι] (e : R)
    (he : e * e = 0) (p q : ι → R)
    (s : Finset ι) : ∏ a ∈ s, (p a + e * q a) = ∏ a ∈ s, p a + e * ∑ b ∈ s,
        q b * ∏ a ∈ s.erase b, p a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.prod_insert hc, ih, Finset.sum_insert hc, Finset.prod_insert hc,
        Finset.erase_insert hc]
    have hs : ∀ b ∈ s, q b * ∏ a ∈ (insert c s).erase b, p a = p c *
        (q b * ∏ a ∈ s.erase b, p a) := by
      intro b hb
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hc hb), Finset.prod_insert (by simp [hc])]
      ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
    linear_combination (q c * ∑ b ∈ s, q b * ∏ a ∈ s.erase b, p a) * he

theorem constraintCoeffs_dualValuation {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) :
    Interpolation.constraintCoeffs (Interpolation.dualValuation z β) = Interpolation.dualValuation
        (Interpolation.constraintCoeffs z) (Interpolation.coefficientVariation z β) := by
  set e : Polynomial (DualNumber A) := Polynomial.C (inr 1) with heDef2
  have he : e * e = 0 := by rw [heDef2, ← map_mul, inr_mul_inr, map_zero]
  have h1 : (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) =
      ∏ a, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod]
  have h2 : (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
      (Polynomial.X - Polynomial.C (z a))).map
      (inlHom A A) = ∑ b, -Polynomial.C (inl (β b) : DualNumber A) *
        ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod, Polynomial.map_sum, Finset.sum_neg_distrib]
  have key : ∏ a, (Polynomial.X - Polynomial.C (Interpolation.dualValuation z β a)) =
      (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) + e *
        (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
            (Polynomial.X - Polynomial.C (z a))).map
          (inlHom A A) := by
    rw [h1, h2, ← prod_add_sq_zero_mul e he]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hd : Interpolation.dualValuation z β a = inl (z a) + inl (β a) * inr 1 := by
      rw [inl_mul_inr, smul_eq_mul, mul_one]; rfl
    rw [hd, heDef2, map_add, map_mul]
    ring
  funext i
  show (∏ a, (Polynomial.X - Polynomial.C (Interpolation.dualValuation z β a))).coeff i = inl (Interpolation.constraintCoeffs z i) + inr
      (Interpolation.coefficientVariation z β i)
  rw [key, Polynomial.coeff_add, heDef2, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_map]
  ext <;> simp [Interpolation.constraintCoeffs, Interpolation.coefficientVariation]

end DualNumberEvaluationIdentities

theorem auxiliary_identities : Interpolation.DualNumberEvaluationIdentities := fun _ _ =>
  ⟨fun _ _ y v f => DualNumberEvaluationIdentities.aeval_dual_valuation y v f, fun _ z β =>
      DualNumberEvaluationIdentities.constraintCoeffs_dualValuation z β⟩

end ArithBounds.CountingFieldsBounds2.Interpolation
