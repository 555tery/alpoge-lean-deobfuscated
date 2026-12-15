/- Reading edition
Defines directional derivatives with fixed parameters and proves chain rules, substitution
identities and formulas for constants, differences and renamed polynomials.
-/

import P.Arithmetic.T.TangentSystemHeightIteration

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.PolynomialDirectionalCalculus
open MvPolynomial ArithmeticCore.V
open ArithmeticCore.V.Main7.SubstMap (subst)

variable {k : Type} [CommRing k]

theorem evalParamsVars_eq_aeval7 {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 c x P = aeval (Sum.elim c x) P := by
  rw [evaluationHom2, aeval_def, algebraMap_int_eq]
  rfl

theorem aeval_aeval6 {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem pderiv_aeval_chain_rule {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m, aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section RepresentsPoint
variable {γ ι : Type} [Fintype ι]

def directionalDeriv2 (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, evaluationHom2 c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem directional_deriv_sub2 (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    directionalDeriv2 c x w (P - Q) = directionalDeriv2 c x w P - directionalDeriv2 c x w Q := by
  simp [directionalDeriv2, sub_mul, Finset.sum_sub_distrib]

theorem directional_deriv_one : directionalDeriv2 c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [directionalDeriv2]

theorem directional_deriv_param (g : γ) : directionalDeriv2 c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [directionalDeriv2, pderiv_X]

theorem directional_deriv_rename_inr [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    directionalDeriv2 c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l, aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, evalParamsVars_eq_aeval7, aeval_rename]
  rfl

theorem directional_deriv_aeval {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    directionalDeriv2 c x w (aeval Φ P) = ∑ m, aeval (fun n => evaluationHom2 c x (Φ n)) (pderiv m P) * directionalDeriv2 c x w (Φ m) := by
  simp only [directionalDeriv2, pderiv_aeval_chain_rule, map_sum, map_mul, evalParamsVars_eq_aeval7, aeval_aeval6, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end RepresentsPoint

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem aeval_subst (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) = evaluationHom2 c x P := by
  rw [subst, evalParamsVars_eq_aeval7]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem pderiv_subst [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr, smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end ArithmeticCore.UniformExplicitBoundsForm.PolynomialDirectionalCalculus
