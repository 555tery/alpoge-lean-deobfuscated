/- Reading edition
Assembles identity, composition, homogeneity, scaling and derivation formulas for linear
substitutions of multivariate polynomials over commutative rings.
-/

import P.Hypersurfaces.H.HypersurfaceReductionFrames
import P.Hypersurfaces.L.LinearSubstitutionAndDerivatives
set_option autoImplicit false

namespace SmoothHypersurfaces2
open MvPolynomial
theorem linear_substitution_identities : SubstitutionLaws := fun _ A _ F =>
  ⟨Construction19.one2 F, fun g h => Construction19.mul g h F, fun g _ => Construction19.hom g F, fun a g _ => Construction19.subst_smul_of_homogeneous g F a, Construction19.is_smooth_form_subst F,
    fun _ _ f => ⟨fun g => Construction19.map_subst3 g F f, fun Y => Construction19.map_infinitesimal_action Y F f, fun I => Matrix.ext fun q r => Construction19.coeff_X_mul_pderiv_map F f r.1 r.2 (I q), Construction19.eval_coeff_map F f, Construction19.isSmoothForm_map F f⟩,
    fun Y I q => Construction19.co Y F (I q), fun g x j => Construction19.eval_pderiv_subst g F (RingHom.id A) x j, fun S g => Construction19.sub2 g F S,
    fun _ _ _ D => ⟨Construction19.coeff_sum_monomial_derivation F D, fun _ H α o => H fun z => o ((Construction19.coeff_sum_monomial_derivation F D α).trans (by rw [z, map_zero])), fun g => Construction19.coeff_derivation_subst g F D fun p => Construction19.coeff_sum_monomial_derivation p D,
      fun g => (Construction19.coeff_derivation_subst g.val F D (Δ := coeffDerivation2 D) fun p => Construction19.coeff_sum_monomial_derivation p D).trans (congrArg _ (by
        rw [act2, Construction19.ac, Units.mul_inv_cancel_left]
        rfl))⟩⟩
end SmoothHypersurfaces2
