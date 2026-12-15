/- Reading edition
Combines Gram determinant bounds with an auxiliary estimate to bound the relevant
expression by a power of R times a sum of squared coefficient minors.
-/

import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements
import P.Hypersurfaces.P.PolynomialPerturbationsAndMinorBounds
set_option autoImplicit false

open MvPolynomial

namespace SmoothHypersurfaces2

theorem gram_bound_by_coefficient_minors : GramDeterminantEstimates → EnergyCoefficientMinorBound := by
  intro gb n d r p c θ e l hm
  obtain ⟨a, K, hK, h⟩ := PolynomialPerturbationBounds.exists_nonvanishing_perturbation_radius (e.φ l)
  refine ⟨a * p, p.factorial * (√(2 / c) * K) ^ (2 * p), fun F ξ R hF hξ hR hb => ?_⟩
  have hp : 0 < K * R ^ a := by positivity
  have k := PolynomialPerturbationBounds.scaled_gram_le_sum_sq_coeff_minors (p := p) (d := d) (fun v : Fin p → EuclideanSpace ℂ (Fin r × Fin r) => gramDet v)
    (fun v M => (gb p _ v).2.2.1 M) (fun v B => (gb p _ v).2.2.2 B) (θ F) (degreeMonomials n d) (fun α hα => PolynomialPerturbationBounds.indexWeight α hα)
    (val F (e.φ l)) (√(2 / c) * (K * R ^ a)) (by positivity) (fun η hη h1 => ?_) ξ hξ
  · refine k.trans (le_of_eq ?_)
    congr 1
    rw [← mul_assoc (√(2 / c)), mul_pow _ (R ^ a), ← pow_mul, mul_assoc (p.factorial : ℝ)]
    congr 3
    ring
  · by_cases hw : val F (e.φ l) = 0
    · rw [hw, norm_zero, zero_mul]; positivity
    · have hu : 0 < ‖val F (e.φ l)‖ := norm_pos_iff.2 hw
      have hs := hm.diskBound2 (fun s => F + s • η) η 0 0 (‖val F (e.φ l)‖ / (K * R ^ a))
        (fun α s _ => (PolynomialPerturbationBounds.has_deriv_at_coeff_add_smul F η α s).differentiableAt.differentiableWithinAt)
        (fun s hs => ⟨PolynomialPerturbationBounds.hom hF hη s, fun k _ φ x _ hx => ?_⟩) (Metric.mem_ball_self (div_pos hu hp))
        (fun α => PolynomialPerturbationBounds.has_deriv_at_coeff_add_smul F η α 0)
      · rw [zero_smul, add_zero] at hs
        exact PolynomialPerturbationBounds.mul_le_sqrt_mul_of_sq_bound hm.pos hu hp hs
      · have h0 : val (F + s • η) (e.φ l) ≠ 0 := by
          have := h (fun α => F.coeff α) (fun α => η.coeff α) R hR hb h1 s (mem_ball_zero_iff.1 hs)
          rw [← PolynomialPerturbationBounds.coeff_add_smul_eq] at this
          exact this
        exact PolynomialPerturbationBounds.eq_zero_of_pderiv_eq_zero_of_pow_mem_span (F + s • η) _ h0 _ (e.cert ℂ _ (PolynomialPerturbationBounds.hom hF hη s) l) k φ x hx

end SmoothHypersurfaces2
