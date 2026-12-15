/- Reading edition
Establishes the imported multiplier bound and the binary form inequalities with nine-level
and three-level tower thresholds for degrees at least three.
-/

import P.Arithmetic.N.NineLevelBinaryFormBoundAssembly
import P.Arithmetic.T.ThreeLevelBinaryFormBoundAssembly
import P.Arithmetic.C.CertificateDepthExponentialBound
import P.Arithmetic.E.EliminationDegreeTowerBound
import P.Arithmetic.C.CoordinateDualInstanceSizeBound
import P.Arithmetic.I.ImportedHeightMultiplierTowerBound
import P.Arithmetic.Q.QuadraticTowerInputBound
import P.Arithmetic.B.BinaryFormThresholdMonotonicity
import P.Arithmetic.B.BinaryFormBoundFromPrimeSelection
import P.Arithmetic.P.PrimeSelectionSizeFourthPower
import P.Arithmetic.P.PrimeSelectionMultiplierTowerBound
import P.Arithmetic.S.SquarefreeHeightAndPolynomialCorollaries
import P.Arithmetic.E.ExplicitHeightAndNaturalTowerBounds

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget

theorem explicit_multiplier_le_tower_nine {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    squarefreeHeightConstant factorizationConstant E.importedConstantZero importedBlockSize (LocalCertificateExistence.rootAuxiliaryOffset q) (LocalCertificateExistence.certificateDepth q) (LocalCertificateExistence.certificateSizeBound q) d q t ≤
      StatementData.expTower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) :=
  imported_multiplier_le_tower_nine certificate_depth_bound elimination_degree_below instance_size_below height_multiplier_below tower_input_bound hq d t

theorem binary_form_tower_nine {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    squarefreeFormHeightBound d q (1 / (t + 1)) (StatementData.expTower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  binary_form_tower_nine_of_bounds certificate_depth_bound elimination_degree_below instance_size_below height_multiplier_below tower_input_bound height_multiplier_mono hq d t (LocalCertificateExistence.squarefree_form_height_bound hq d t)

theorem binary_form_tower_three {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    squarefreeFormHeightBound d q (1 / (t + 1)) (StatementData.expTower 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  binary_form_tower_three_of_bounds certificate_depth_bound elimination_degree_below instance_size_below tower_input_bound height_multiplier_mono binary_form_of_prime_selection selection_size_fourth_power_bound prime_selection_multiplier_below
    (TowerConstants2.uniformBound_primeSelection ConstantTuple2.Sized2.length_to_selection_reduction TowerConstants2.prime_selection_of_coordinate_vanishing TowerConstants2.primeSelectionToHeightReduction_holds) hq d t

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
