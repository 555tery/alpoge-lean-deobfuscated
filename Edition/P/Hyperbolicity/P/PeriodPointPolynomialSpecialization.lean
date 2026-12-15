/- Reading edition
Relates polynomial evaluation after complexification to evaluation at complex points and
shows that equal field evaluations specialize equally at period points.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def evalParamsVarsHom (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  Polynomial.eval₂RingHom (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

theorem residue_hom_eq_fraction_value (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    evalParamsVarsHom ξ t S = evalPolynomialAtParams ξ t S := rfl

theorem fraction_value_C (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    evalPolynomialAtParams ξ t (Polynomial.C h) = aeval ξ h :=
  Polynomial.eval₂_C _ _

variable [Algebra k ℂ]

def evalAtPointHom (p : ComplexVec n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  Polynomial.eval₂RingHom (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

theorem point_eval_eq_eval_complexification (p : ComplexVec n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    evalAtPointHom p S = evalAt4 (complexifyPolynomial S) p := by
  have hcomp : (eval p.1).comp (map (algebraMap k ℂ)) =
      (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom :=
    RingHom.ext fun h => by simp [eval_map, aeval_def]
  rw [evalAt4, complexifyPolynomial, Polynomial.eval₂_map, hcomp]
  rfl

theorem point_eval_C_eq_eval_map (p : ComplexVec n × ℂ) (h : MvPolynomial (Fin n) k) :
    evalAtPointHom p (Polynomial.C h) = eval p.1 (map (algebraMap k ℂ) h) := by
  rw [evalAtPointHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eval_map]
  exact aeval_def p.1 h

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n}

theorem IsPrimitiveElementRepresentation.point_eval_zero_of_residue_zero (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z)
    {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : evalParamsVarsHom ξ t S = 0) {p : ComplexVec n × ℂ} (hp : p ∈ Z.periodPoints2) : evalAtPointHom p S = 0 := by
  obtain ⟨P, hP, -, hKer⟩ := hDataZ.2.1
  obtain ⟨Q, rfl⟩ := (hKer S).1 hS
  have hPp : evalAtPointHom p P = 0 := by
    rw [point_eval_eq_eval_complexification, ← hP]
    exact hp.1
  rw [map_mul, hPp, zero_mul]

theorem IsPrimitiveElementRepresentation.point_eval_eq_of_residue_eq (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (hS : evalParamsVarsHom ξ t S = evalParamsVarsHom ξ t S') {p : ComplexVec n × ℂ}
    (hp : p ∈ Z.periodPoints2) : evalAtPointHom p S = evalAtPointHom p S' := by
  have hdiff := hDataZ.point_eval_zero_of_residue_zero (S := S - S') (by rw [map_sub, hS, sub_self]) hp
  rwa [map_sub, sub_eq_zero] at hdiff

theorem IsPrimitiveElementRepresentation.point_eval_C_delta (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (p : ComplexVec n × ℂ) :
    evalAtPointHom p (Polynomial.C Δ) = eval p.1 Z.additional_joint_input_proof := by
  rw [hDataZ.1]
  exact point_eval_C_eq_eval_map p Δ

end ArithmeticCore.Hyperbolic2
