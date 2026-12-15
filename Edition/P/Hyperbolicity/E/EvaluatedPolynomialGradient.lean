/- Reading edition
Defines the gradient of a multivariate polynomial evaluated by an algebra homomorphism by
applying the homomorphism to each formal partial derivative.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds

namespace ArithmeticCore.Hyperbolic2.JacobianRankCriterion

open MvPolynomial

variable {k F : Type} [Field k] [CommRing F] [Algebra k F] {N : ℕ}

noncomputable def evaluatedGradient (φ : MvPolynomial (Fin N) k →ₐ[k] F) (g : MvPolynomial (Fin N) k) :
    Fin N → F :=
  fun i => φ (pderiv i g)

end ArithmeticCore.Hyperbolic2.JacobianRankCriterion
