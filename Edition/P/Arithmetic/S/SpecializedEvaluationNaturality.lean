/- Reading edition
Proves by polynomial induction that evaluating after parameter specialization commutes
with applying a ring homomorphism to parameters and variable values.
-/

module
public import P.Arithmetic.W.WittAuxiliaryNormDivisibility

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open MvPolynomial ArithmeticCore.V.QuotientClosure
open ArithmeticCore.V (evaluationHom2)

theorem specialization_evaluation_naturality : SpecializationEvaluationNaturality := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, evaluationHom2]
  | add p q hp hq => simp only [specialize, evaluationHom2, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, evaluationHom2, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
