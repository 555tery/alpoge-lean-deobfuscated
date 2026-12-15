/- Reading edition
Combines the truncated addition law, valuation bounds, the torsion product identity and
uniformization to obtain height, radical and prime bounds, and realizes theta torsion data
Galois-equivariantly.
-/

import P.Arithmetic.S.SerreUniformityFullImageBounds
import P.Arithmetic.R.RadicalHeightCorollaries

namespace ArithmeticCore.EllipticCurves.SimplifiedThreshold

open ArithmeticResults ArithmeticResults.EllipticArithmetic ArithmeticCore.ExtendedVars.RationalPlaces

theorem height_radical_prime_bounds_hold : heightOrRadicalBound ∧ heightBoundStatement ∧ uniformPrimeBound :=
  radical_height_uniform_bounds truncated_x_addition_law torsion_product_valuation_bounds torsion_product_identity_holds
      complex_uniformization_holds
    exists_variable_change_add_equiv

theorem theta_galois_realization_holds : ThetaTorsionGaloisRealization :=
  theta_realization_of_modular_data modular_value_galois_compatibility eisenstein_forms_galois_action
      theta_eta_transformation_expansion complex_uniformization_holds torsion_product_identity_holds

end ArithmeticCore.EllipticCurves.SimplifiedThreshold
