/- Reading edition
Computes traces over k(t) of functions on a plane model as coefficients of remainders
modulo the plane equation, using division by the derivative and polynomial tails.
-/

module
public import P.Arithmetic.P.PolynomialTailsAndTraceDuality
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters

@[expose] public section

noncomputable section

open FunctionFields Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {t y : F} {G : k[X][Y]} (hG : IsPlaneModel t y G) (ht : IsSeparatingElement k t)
include hG ht

theorem IsPlaneModel.trace_mul_tail_div_deriv_eq_coeff (A : k[X][Y]) (j : ℕ) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A * aevalAeval t y (polynomialTail G j) /
      aevalAeval t y (derivative G)) = aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff j) := by
  have := hG.finite_dimensional
  have := ht.2
  have h := _root_.ArithmeticCore.FrobeniusProjectiveFiltration.trace_mul_tail_div_deriv_eq_coeff hG.adjoin_generator_eq_top
    (A.map (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom) j
  rw [hG.minpoly_eq_map_aeval, polynomialTail_map, derivative_map, ← map_modByMonic _ hG.monic, coeff_map,
    aeval_map_adjoin_gen_eq_aevalAeval, aeval_map_adjoin_gen_eq_aevalAeval, aeval_map_adjoin_gen_eq_aevalAeval] at h
  exact h

theorem IsPlaneModel.trace_div_deriv_eq_top_coeff (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A / aevalAeval t y (derivative G)) =
      aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff (G.natDegree - 1)) := by
  have := hG.trace_mul_tail_div_deriv_eq_coeff ht A (G.natDegree - 1)
  rwa [polynomialTail_top_eq_one hG.monic hG.nat_degree_pos, map_one, mul_one] at this

theorem IsPlaneModel.trace_eq_coeff_mul_derivative (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A) =
      aeval (AdjoinSimple.gen k t) (((A * derivative G) %ₘ G).coeff (G.natDegree - 1)) := by
  rw [← hG.trace_div_deriv_eq_top_coeff ht, map_mul, mul_div_assoc,
    div_self (hG.derivative_ne_zero_iff_separating.2 ht), mul_one]

end ArithmeticCore.FrobeniusProjectiveFiltration
