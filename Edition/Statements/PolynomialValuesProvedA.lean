/- Reading edition
The binary polynomial is evaluated at integer pairs. Its values can be rational. The proof
applies the imported sparsity bound.
-/

import Statements.PolynomialValues
import P.Arithmetic.S.ShafarevichPairingConsequences

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialValues3

theorem binary_rational_evaluation_eq : @PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.ArithmeticCore.Deduction2.BinaryValues2.ev := rfl
theorem binary_integer_evaluation_eq : @PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.ArithmeticCore.Deduction2.BinaryValues2.val := rfl
theorem landau_sparsity_eq : @PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew = @_root_.ArithmeticCore.Deduction2.BinaryValues2.sourceLandauFew := rfl
theorem sparsity_if_bounded_below_eq : @PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow = @_root_.ArithmeticCore.Deduction2.BinaryValues2.sourceFewIfBelow := rfl

theorem target_matches : PolynomialValues.FewValues = (_root_.ArithmeticCore.Deduction2.BinaryValues2.sourceFewIfBelow) := rfl

theorem published_result : PolynomialValues.FewValues := Eq.mpr target_matches _root_.ArithmeticCore.Deduction2.BinaryValues2.fewValuesProof

end PolynomialValues3
