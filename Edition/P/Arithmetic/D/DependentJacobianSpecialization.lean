/- Reading edition
Proves that parameter substitution preserves addition and multiplication and relates
evaluation of dependent partial derivatives and Jacobian determinants to renamed
polynomials.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses Indices2
open ArithmeticCore.V.Main7.SubstMap (subst)

namespace DependentJacobianSpecialization

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev stageFactor : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ SectionInputIndex s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem subst_add2 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem subst_mul3 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem eval_subst_eq_eval_rename_stage_factor (c : γ → R) (x : SectionInputIndex s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => evaluationHom2 c x (coord2 l)) (subst c P) =
      evaluationHom2 c x (rename stageFactor (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, evaluationHom2]
  | add p q hp hq => simp only [subst_add2, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [subst_mul3, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, evaluationHom2, coord2, stageFactor]

theorem eval_pderiv_subst_eq_eval_rename (c : γ → R) (x : SectionInputIndex s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => evaluationHom2 c x (coord2 l)) (pderiv (Sum.inr j) (subst c P)) =
      evaluationHom2 c x (rename stageFactor (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst_add2, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => evaluationHom2 c x (coord2 l)) (pderiv (Sum.inr j) (subst c (X v))) =
        evaluationHom2 c x (rename stageFactor (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, evaluationHom2, coord2, stageFactor, pderiv_X, Pi.single_apply]
    simp only [subst_mul3, map_mul, pderiv_mul, map_add, hp, hX, eval_subst_eq_eval_rename_stage_factor]

end DependentJacobianSpecialization

open DependentJacobianSpecialization in
theorem dependent_jacobian_specialization : DependentJacobianSpecialization := by
  intro s r φ R _ 𝓛 c x
  simp only [jacobian5, jacobianDetPoly]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact eval_pderiv_subst_eq_eval_rename c x j (𝓛.ρ i)

end ArithmeticCore.FixedDegree2
