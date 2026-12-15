/- Reading edition
Shows that the augmented homogeneous form evaluated at (a, b) equals b raised to the
degree plus one times the polynomial evaluated at a/b for nonzero b.
-/

module
public import P.Arithmetic.N.NumberFieldPolynomialRadicalStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial NumberField

theorem number_field_form_eval_identity : NumberFieldFormEvalIdentity := by
  intro F _ _ g a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  simp only [ArithmeticCore.Gadget.evalBinaryForm, augmentedHomogenization2, MvPolynomial.eval_mul, MvPolynomial.eval_X, map_sum,
    MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hPowBound8 : (b : F) ^ (g.natDegree + 1) = b * b ^ (g.natDegree - i) * b ^ i := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  rw [Algebra.smul_def, div_pow, hPowBound8]
  field_simp

end ArithmeticCore.PolynomialValues2
