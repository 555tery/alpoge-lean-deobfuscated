/- Reading edition
Combines arithmetic computability results to establish computability of the required
degree, height threshold, imported block size, and explicit auxiliary constants.
-/

import P.Arithmetic.D.DegreeAndThresholdComputabilityStatements
import P.Arithmetic.C.ComputabilityOfUniformAbcBounds

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore ArithmeticCore.HeightElimination

theorem computable_required_degree2 : requiredDegreeComputability := fun _ _ s _ _ hm hk =>
  have cl := computable_lambda s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  computable_required_degree s Computable.fst (computable_exponent_r Computable.fst Computable.snd) cl (hm.comp cl) (hk.comp cl)

theorem computable_height_threshold2 : heightThresholdComputability := fun _ _ _ _ _ hc hFn hQ => computable_height_threshold hc Computable.fst Computable.snd hFn hQ

theorem computable_transfer_bound : ImportedBlockSizeComputabilityReduction := fun _ _ =>
  computable_nat_mul (computable_nat_mul (computable_nat_const 32) (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 1)) (computable_nat_const 2)))
    (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 128) (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 2)) (computable_nat_const 2)))
      (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 2)) (computable_nat_const 5))) (computable_nat_mul (computable_nat_const 16) (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 2)) (computable_nat_const 5))))
      (computable_nat_mul (computable_nat_const 16) (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 1)) (computable_nat_const 3))))

theorem computable_imported_constant_size : importedConstantSizeComputability := fun _ _ =>
  computable_nat_pow (computable_nat_const 2) (computable_nat_pow (computable_nat_const 2) (computable_nat_pow (computable_nat_const 2) (computable_nat_add Computable.id (computable_nat_const 4))))

theorem computable_factorization_bound : factorizationBoundComputability := fun _ _ =>
  computable_nat_mul (computable_nat_const 100) (computable_nat_add (computable_nat_mul (computable_nat_const 100) (computable_nat_pow (computable_nat_add Computable.fst (computable_nat_const 1)) (computable_nat_const 3)))
    (computable_nat_mul (computable_nat_add Computable.fst (computable_nat_const 1)) (computable_nat_pow Computable.snd (computable_nat_const 4))))

end ArithmeticCore.E.AdmissibleBounds
