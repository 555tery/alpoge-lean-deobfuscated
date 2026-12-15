/- Reading edition
Derives the computability statement for an explicit transfer bound by composing arithmetic
operations on computable natural functions.
-/

import P.Arithmetic.A.ArithmeticComputabilityReduction
import P.Arithmetic.C.ComputableNaturalArithmeticPart2

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore ArithmeticCore.HeightElimination

theorem computable_transfer_bound : ImportedBlockSizeComputabilityReduction := fun _ _ =>
  computable_nat_mul (computable_nat_mul (computable_nat_const 32) (computable_nat_pow (computable_nat_add Computable.id
      (computable_nat_const 1)) (computable_nat_const 2)))
    (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 128)
        (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 2)) (computable_nat_const 2)))
      (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 2)) (computable_nat_const 5)))
          (computable_nat_mul (computable_nat_const 16) (computable_nat_pow (computable_nat_add Computable.id
              (computable_nat_const 2)) (computable_nat_const 5))))
      (computable_nat_mul (computable_nat_const 16) (computable_nat_pow (computable_nat_add Computable.id
          (computable_nat_const 1)) (computable_nat_const 3))))

end ArithmeticCore.E.AdmissibleBounds
