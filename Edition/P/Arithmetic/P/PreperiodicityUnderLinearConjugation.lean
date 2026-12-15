/- Reading edition
Shows that conjugation intertwines iterated lifts and scales determinants by a nonzero
factor, preserving and reflecting preperiodicity of coordinate vectors.
-/

module
public import P.Arithmetic.C.ConjugationInvariance

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

namespace PreperiodicUnderConjugation

variable {F : Type} [Field F] {δ : ℕ}

theorem iterate_lift_mulVec_of_conjugate {f g : HomogeneousMap2 F δ} {M : GL (Fin 2) F} (h : f.IsConjugateBy g M)
    (x : Fin 2 → F) (n : ℕ) :
    g.lift^[n] ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

theorem det_mulVec_mulVec (A : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) :
    wedge3 (A.mulVec u) (A.mulVec v) = A.det * wedge3 u v := by
  simp only [wedge3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem gl_mulVec_eq_zero_iff (M : GL (Fin 2) F) (x : Fin 2 → F) :
    (M : Matrix (Fin 2) (Fin 2) F).mulVec x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have := congrArg (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec) hx
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  · rintro rfl
    exact Matrix.mulVec_zero _

theorem det_ne_zero4 (M : GL (Fin 2) F) : (M : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
  (Matrix.isUnit_det_of_invertible _).ne_zero

end PreperiodicUnderConjugation

open PreperiodicUnderConjugation in
theorem preperiodic_iff_of_conjugate : PreperiodicUnderConjugation := by
  intro F _ δ f g M h x
  unfold HomogeneousMap2.isPreperiodic
  simp only [iterate_lift_mulVec_of_conjugate h, det_mulVec_mulVec, mul_eq_zero, det_ne_zero4 M, false_or, ne_eq,
    gl_mulVec_eq_zero_iff]

end ArithmeticCore.UniformDegreeBound2
