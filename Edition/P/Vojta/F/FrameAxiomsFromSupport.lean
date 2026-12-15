/- Reading edition
Verifies the frame differential axioms by collecting lemmas on support cardinality, pole
degree of regular forms and derivatives, and uniqueness of a low pole degree zero.
-/

import P.Vojta.C.CanonicalDivisorAndDerivativeBounds
import P.Vojta.D.DivisorSpacesAndLocalParameters

namespace ArithmeticCore.Vojta
open ValuedFunctionFields DivisorSpaces

theorem frame_axioms_statement_holds : FrameAxiomsStatement := fun L _ _ _ _ _ _ _ =>
  { ramificationIndex := canonical_support_card_le L
    form := pole_degree_regular_form_le L
    exists_dualising_nodal_derivation2 := pole_degree_derivative_le L
    single := exists_unique_zero_pole_degree_le L
    param := exists_uniformizer_pole_degree_le L
    mem := mem_regular_forms_iff_local L
    rank := finrank_regular_one_forms L
    ext := frame_ext_of_coordinate_eq L }

end ArithmeticCore.Vojta
