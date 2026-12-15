/- Reading edition
Reduces an irreducible plane equation of function-field genus at least two to a weighted
auxiliary model. Each coordinate is either directly bounded or controlled by a point on
that model.
-/

import P.Arithmetic.E.EffectiveMordellHeightTransferPart2
import P.Arithmetic.C.ConditionalPlaneHeightConclusion

noncomputable section
namespace ArithmeticCore.EffectiveMordell3
open NumberField PlaneModel2

theorem bounded_polynomial_data_reduction : BoundedHomogeneousPlaneModelExists :=
  polynomial_data_from_model_bounds bounded_plane_model_exists2 ramified_place_uniformizer_representation
    (adapted_generator_reduction finite_place_bounds_and_integrality local_derivative_estimate
        (pole_clearing_from_local_derivative local_derivative_estimate) ramified_place_uniformizer_representation
        iterated_derivative_numerator_bound)
    bounded_integral_generator_equation exists_shift_large_norm_denominator planeModelNormBound_holds

theorem plane_curve_coordinate_height_bound : GenusTwoOrMoreCoordinateBound := by
  intro d δ K _ _ i G H hd hG hLargeHeight hH P hP j
  obtain ⟨N, hDegLeDelta, G', α, β, lam, hD, hS, hPoints⟩ := bounded_polynomial_data_reduction δ K i G H hG hLargeHeight hH
  rw [hd] at hS hPoints
  have hT := weighted_parameter_height_bound (28 * δ ^ 9) N d K hd G' α β lam hD
  have hOneLeD : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ : (2 : ℝ) ≤ δ := by exact_mod_cast hD.N2.trans hDegLeDelta
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD
  have hHNonneg : 0 ≤ H := (ht_nonneg _).trans (hH 0)
  have hL := log_abs_discr_nonneg43 K
  have hDeltaLeDeltaMulD : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hX : (2 : ℝ) ≤ 15 * δ * d := by linarith
  have hc : ((δ : ℝ) * d + 2) ^ 200 ≤ (15 * δ * d : ℝ) ^ 200 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 200 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsize : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
    have : 15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
      calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
        _ = 420 * δ ^ 10 * d := by ring
        _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_self_pow (by norm_num) d)
        _ = (15 * δ * d) ^ 10 := by ring
    exact_mod_cast this
  have he : 10 * (7 * 10 ^ 15 * d) + 2 * 200 + 2 ≤ 10 ^ 17 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 17 * d = e' at he ⊢
  have hProductNonneg : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
  have hY := (pow_le_pow_left₀ hProductNonneg hsize e).trans_eq (pow_mul _ _ _).symm
  generalize ((δ : ℝ) * d + 2) ^ 200 = c at hc hS hPoints
  generalize ((δ : ℝ) + 2) ^ 6 = c' at hc' hPoints
  generalize (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) = Y at hT hY hProductNonneg
  generalize (15 * δ * d : ℝ) = X at hX hc hc' hY ⊢
  rcases hPoints P hP j with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX hHNonneg hL (pow_nonneg hProductNonneg e) hY he
      (hS.trans (mul_le_mul hc (by linarith) (by linarith) (by positivity))) ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul hc' (by linarith) (by linarith [ht_nonneg t]) (by positivity)))

end ArithmeticCore.EffectiveMordell3
