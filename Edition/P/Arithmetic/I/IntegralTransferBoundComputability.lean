/- Reading edition
Establishes computability of the integral coordinate transfer bound by composing
computable natural constants, addition, multiplication, and exponentiation.
-/

import P.Arithmetic.T.TransferBoundComputabilityStatement
import P.Arithmetic.C.ComputableNaturalArithmetic

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore

theorem computable_transfer_bound : transferBoundComputability := fun _ _ =>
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
