/- Reading edition
Expands the augmented rational form at integer coordinates to identify its value with the
second coordinate times the weighted homogenization.
-/

module
public import P.Arithmetic.R.RationalBinaryFormReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial NumberField

theorem rational_form_eval_identity : RationalFormEvalIdentity := by
  intro g a b
  simp only [ArithmeticCore.Gadget.evalBinaryForm, yHomogenization, ArithmeticResults.homogenizedEval2, MvPolynomial.eval_mul,
    MvPolynomial.eval_X, map_sum, MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  rfl

end ArithmeticCore.PolynomialValues2
