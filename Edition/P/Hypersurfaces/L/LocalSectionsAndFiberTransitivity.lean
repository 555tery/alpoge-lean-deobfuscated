/- Reading edition
Uses coordinate dependence to construct local families of algebra homomorphisms and show
that homomorphisms agreeing on the distinguished element are related by the finite group
action.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.Hypersurfaces.L.LocalHolomorphicSectionsOfGroupCovers

set_option autoImplicit false
namespace SmoothHypersurfaces2

theorem local_sections_and_fiber_transitivity : LocalHolomorphicSections := fun _ _ G _ _ _ _ _ _ _ _ _ h =>
  have := Fintype.ofFinite G
  ⟨fun t ht => SubstitutionLaws3.exists_local_section_of_free_fiber h.transcendental2 h.fixed t fun φ g e => h.free φ g (e ▸ ht), fun φ ψ _ e => SubstitutionLaws3.trans h.fixed φ ψ e⟩

end SmoothHypersurfaces2
