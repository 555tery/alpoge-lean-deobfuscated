/- Reading edition
Proves that homogeneous forms with elimination certificates are parameterized by a
universal family that is homogeneous, compatible with ring maps and surjective onto forms
with bounded certificate degrees.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Hypersurfaces.M.MonomialWordExpansions

set_option autoImplicit false
namespace SmoothHypersurfaces2.Vojta
open MvPolynomial

theorem universal_form_parameterization : JacobianEncodingProperties := by
  intro n d N A _
  refine ⟨fun y => ⟨jacobian_encoding.hom _, fun h k _ φ x _ hx => _root_.funext fun i => jacobian_encoding.coordinate_eq_zero_of_pow_eq_sum_mul φ x (h i) hx, fun B _ φ => ?_⟩, fun F G hF hG => ?_⟩
  · have e1 : formOfCoefficients (φ ∘ y) = map φ (formOfCoefficients y) := by
      simp only [formOfCoefficients, map_sum, map_mul, map_prod, map_C, map_X, Function.comp_apply]
    have e2 : ∀ i j, jacobianMultiplier (φ ∘ y) i j = map φ (jacobianMultiplier y i j) := fun i j => by
      simp only [jacobianMultiplier, map_sum, map_mul, map_prod, map_C, jacobian_encoding.opt, Function.comp_apply]
    have hNullIff : ∀ i, (X i ^ N = ∑ j, jacobianMultiplier (φ ∘ y) i j * pderiv j (formOfCoefficients (φ ∘ y))) ↔
        map φ (X i ^ N) = map φ (∑ j, jacobianMultiplier y i j * pderiv j (formOfCoefficients y)) := fun i => by
      simp only [e1, e2, map_sum, map_mul, map_pow, map_X, pderiv_map]
    exact ⟨e1, fun h i => (hNullIff i).2 (congrArg _ (h i)), fun hφ h i => map_injective φ hφ ((hNullIff i).1 (h i))⟩
  · obtain ⟨a, ha⟩ := jacobian_encoding.exists_word_expansion_of_homogeneous hF
    choose b hb using fun i j => jacobian_encoding.exists_word_expansion_of_total_degree_le (hG i j)
    exact ⟨Sum.elim a fun q => b q.1.1 q.1.2 q.2, ha, _root_.funext fun i => _root_.funext fun j => hb i j⟩

end SmoothHypersurfaces2.Vojta
