/- Reading edition
Assembles torsion reduction and modular inputs to show containment of SL2 implies full
image, then concludes the discriminant-based full-image bound.
-/

import P.AdditionalResults.E.ExplicitLargePrimeCurveUniformityPart2
import P.Consequences.G.GaloisTorsionCoordinateReduction
import P.Consequences.T.ThetaRealizationFromModularTransformations
import P.Consequences.M.ModularValueGaloisCompatibility
import P.Consequences.E.EisensteinFormsGaloisAction
import P.Arithmetic.T.ThetaEtaMainAssembly
import P.Consequences.M.Mod24ThetaWeightEigenfunction
import P.Consequences.E.ExplicitFiniteWeilRepresentation
import P.Consequences.F.FundamentalDomainUniformizationBound

namespace ArithmeticCore.EllipticCurves.UniformityBounds

open ArithmeticResults ArithmeticCore.ExtendedVars.RationalPlaces

theorem sl_containment_implies_full_image : SLContainmentImpliesFullImage :=
  galois_torsion_reduction
    (theta_realization_of_modular_data modular_value_galois_compatibility eisenstein_forms_galois_action
        theta_eta_transformation_expansion uniformization_group_hom geometric_torsion_product_identity)
    theta_weight_exists exists_weil_representation bounded_fundamental_domain_modulus

theorem full_image_discriminant_bound : NumberFieldFullImageBound discriminantBound :=
  full_image_of_discriminant_bound large_prime_reduction_property sl_containment_implies_full_image

end ArithmeticCore.EllipticCurves.UniformityBounds
