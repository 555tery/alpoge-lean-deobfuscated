/- Reading edition
Derives a logarithmic height bound for u, linear in b and the heights of the parameters τ,
by evaluating a bounded integer polynomial relation and applying the main reduction
estimate.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Hypersurfaces.H.HeightBoundsForPolynomialRoots

namespace SmoothHypersurfaces2.Vojta
open MvPolynomial

theorem log_height_le_of_bounded_relation : WordPolynomialBounds → ImplicitDerivativeHeightBound := by
  intro _ b ι K _ _ _ τ u v ⟨R, ⟨a, ha, e⟩, z, n, _⟩
  obtain ⟨p, q⟩ := InertiaFiniteness.ev τ u R
  refine InertiaFiniteness.log_height_root_of_word_polynomial_le (aeval fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ) : MvPolynomial (Option ι) ℤ →ₐ[ℤ] Polynomial K).toRingHom C (fun o => o.elim 1 X) τ u
    (map_one _) (aeval_X _ _) (fun i => aeval_X _ _) a ha e (fun r => n (q.symm.trans ?_)) (p.trans z)
  rw [show aeval (fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ)) R = 0 from r, Polynomial.derivative_zero, Polynomial.eval_zero]

end SmoothHypersurfaces2.Vojta
