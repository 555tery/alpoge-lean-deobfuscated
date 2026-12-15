/- Reading edition
Establishes computability of the imported auxiliary constant and of the vanishing
threshold constructed from two computable natural functions.
-/

import P.Arithmetic.C.ComparisonAndThresholdHypothesisAliases
import P.Arithmetic.C.ComputableIterationAndPowerTowers
import P.Arithmetic.C.ComputableDegreeAndHeightBounds

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore ArithmeticCore.E ArithmeticCore.HeightElimination

theorem computable_vanishing_threshold : thresholdComputability := by
  have hC := computable_imported_constant_size primrec_two_nat_pow computable_nat_arithmetic
  refine ⟨(computable_nat_pow (computable_nat_const 2) (computable_nat_pow (computable_nat_const 2) (computable_nat_add (computable_nat_mul (computable_nat_const 100000) Computable.id) (computable_nat_const 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have hComputable : Computable (importedConstantM D P) :=
    (hP.comp (computable_nat_mul (computable_nat_mul (computable_nat_const 2) Computable.id) (hD.comp (computable_nat_mul (computable_nat_const 20) (computable_nat_pow Computable.id (computable_nat_const 4)))))).of_eq
      fun k => rfl
  have hComputSeq : Computable (importedConstantC (importedConstantM D P)) := (computable_nat_mul (computable_nat_add (hComputable.comp hC) (computable_nat_const 1)) hC).of_eq fun k => rfl
  exact (computable_nat_pow (computable_nat_mul (computable_nat_mul (computable_nat_const (10 ^ 4)) (computable_nat_pow Computable.id (computable_nat_const 8)))
    (computable_nat_add (hComputSeq.comp (computable_nat_mul (computable_nat_const 1000) (computable_nat_pow Computable.id (computable_nat_const 8)))) (computable_nat_const 1))) (computable_nat_const 2)).of_eq fun k => rfl

end ArithmeticCore.E.AdmissibleBounds
