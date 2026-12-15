/- Reading edition
Match the height condition on the plane octic before transporting the bound away from the
lines.
-/

import Statements.FourTermEquation
import P.Arithmetic.P.PlaneOcticMainAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticResults2

theorem four_term_log_prime_sum_eq : @FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count = @_root_.ArithmeticCore.DiophantineExamples.Field.primeLogNormSum := rfl
theorem four_term_height_bound_eq : @FourTermEquation.Arithmetic.PlaneOctic.HeightLe = @_root_.ArithmeticCore.PlaneOctic2.sourceHeightLe := rfl
theorem off_lines_predicate_eq : @FourTermEquation.Arithmetic.PlaneOctic.OffLines = @_root_.ArithmeticCore.PlaneOctic2.sourceOffLines := rfl

theorem target_matches : FourTermEquation.Bound = (_root_.ArithmeticCore.PlaneOctic2.sourceOffLines) := rfl

theorem published_result : FourTermEquation.Bound := Eq.mpr target_matches _root_.ArithmeticCore.PlaneOctic2.offLinesProof

end ArithmeticResults2
