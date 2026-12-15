/- Reading edition
Uses joint measure moments to derive pairing, scaling, and distance identities for
filtrations and establishes the complete CAT(0) structure using half the filtration sum as
midpoint.
-/

module

public import P.Auxiliary.F.FiltrationMetricCompleteness
public import P.Auxiliary.G.GeodesicConvexityAndRigidity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2.FiltrationCalculus
variable {L : Type*} [CompleteValuedLattice L]

theorem integrable_mul_comp (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable_mul (memLp_snd_jointMeasure x y)

theorem inner_self_eq_integral_sq (x : Filtration2 L) : gram2 x x = ∫ a, a ^ 2 ∂x.extendedGroupLaw := by
  rw [gram2, jointMeasure_self, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem inner_self_eq_integral_fst_sq (x y : Filtration2 L) : gram2 x x = ∫ p, p.1 ^ 2 ∂jointMeasure x y := by
  rw [inner_self_eq_integral_sq, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem inner_self_eq_integral_snd_sq (x y : Filtration2 L) : gram2 y y = ∫ p, p.2 ^ 2 ∂jointMeasure x y := by
  rw [inner_self_eq_integral_sq, ← map_snd_jointMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integral_quadratic_eq_inner (x y : Filtration2 L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂jointMeasure x y = α * gram2 x x + β * gram2 y y + γ * gram2 x y := by
  have h₁ := (memLp_fst_jointMeasure x y).integrable_sq.const_mul α
  have h₂ := (memLp_snd_jointMeasure x y).integrable_sq.const_mul β
  have h₃ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2 + β * p.2 ^ 2) (jointMeasure x y) := h₁.add h₂
  rw [integral_add h₃ ((integrable_mul_comp x y).const_mul γ), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, ← inner_self_eq_integral_fst_sq, ← inner_self_eq_integral_snd_sq, ← gram2]

theorem dist_sq_eq_inner (x y : Filtration2 L) : dist x y ^ 2 = gram2 x x + gram2 y y - 2 * gram2 x y := by
  calc dist x y ^ 2 = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + -2 * (p.1 * p.2)) ∂jointMeasure x y := by
        rw [dist_sq_eq_integral_shiftOverlap]; congr 1; ext p; ring
    _ = gram2 x x + gram2 y y - 2 * gram2 x y := by rw [integral_quadratic_eq_inner]; ring

theorem inner_scale_scale (s t : ℝ≥0) (x y : Filtration2 L) : gram2 (scale_transfer_props s x)
    (scale_transfer_props t y) = s * t * gram2 x y := by
  rw [gram2, jointMeasure_scale, integral_map (by fun_prop) (by fun_prop), gram2, ← integral_const_mul]
  congr 1; ext p; ring

theorem scale_one (x : Filtration2 L) : scale_transfer_props 1 x = x := by ext a; simp [step_scale]

theorem scale_zero (x : Filtration2 L) : scale_transfer_props 0 x = const 0 := by ext a; simp [step_scale]

theorem inner_scale_right (t : ℝ≥0) (x y : Filtration2 L) : gram2 x (scale_transfer_props t y) = t * gram2 x y := by
  simpa [scale_one] using inner_scale_scale 1 t x y

theorem inner_const_zero_right (x : Filtration2 L) : gram2 x (const 0) = 0 := by
  simpa [scale_zero] using inner_scale_right 0 x x

theorem dist_const_zero_sq (x : Filtration2 L) : dist x (const 0) ^ 2 = gram2 x x := by
  rw [dist_sq_eq_inner, inner_const_zero_right, inner_const_zero_right]; ring

theorem inner_sum_self (x y : Filtration2 L) : gram2 (sum2 x y) (sum2 x y) = gram2 x x + gram2 y y + 2 * gram2 x y := by
  calc gram2 (sum2 x y) (sum2 x y) = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂jointMeasure x y := by
        rw [inner_self_eq_integral_sq, measure_sum, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = gram2 x x + gram2 y y + 2 * gram2 x y := by rw [integral_quadratic_eq_inner]; ring

theorem inner_self_sum (x y : Filtration2 L) : gram2 x (sum2 x y) = gram2 x x + gram2 x y := by
  calc gram2 x (sum2 x y) = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂jointMeasure x y := by
        rw [gram2, jointMeasure_sum_right, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = gram2 x x + gram2 x y := by rw [integral_quadratic_eq_inner]; ring

theorem filtration_box_structure : CompleteCATZeroSpace (Filtration2 L) := by
  have := importedComplete (L := L)
  refine CompleteCATZeroSpace.of_dense_midpoint_inequality dense_finite_step_range fun x hx y hy =>
      ⟨scale_transfer_props (1 / 2) (sum2 x y), fun z _ => ?_⟩
  have hDist4 := gram_add_le_gram_sum z hx hy
  rw [dist_sq_eq_inner, dist_sq_eq_inner, dist_sq_eq_inner, dist_sq_eq_inner, inner_scale_scale, inner_scale_right, inner_sum_self]
  push_cast
  linarith

theorem scale_mul (s t : ℝ≥0) (x : Filtration2 L) : scale_transfer_props (s * t) x = scale_transfer_props s
    (scale_transfer_props t x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, scale_zero, scale_zero]
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · have pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    rw [mul_zero, scale_zero, step_scale_of_ne_zero hs, step_const, step_const]
    simp only [div_le_iff₀ pos, zero_mul]
  · rw [step_scale_of_ne_zero (mul_ne_zero hs ht), step_scale_of_ne_zero hs, step_scale_of_ne_zero ht, NNReal.coe_mul, div_div]

theorem dist_scale_scale (t : ℝ≥0) (x y : Filtration2 L) : dist (scale_transfer_props t x) (scale_transfer_props t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_eq_inner, dist_sq_eq_inner, inner_scale_scale,
      inner_scale_scale, inner_scale_scale]
  ring

theorem dist_scale_same_point (s t : ℝ≥0) (x : Filtration2 L) :
    dist (scale_transfer_props s x) (scale_transfer_props t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist_const_zero_sq, dist_sq_eq_inner, inner_scale_scale,
    inner_scale_scale, inner_scale_scale]
  ring

theorem dist_left_half_sum (x y : Filtration2 L) : dist x (scale_transfer_props (1 / 2) (sum2 x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_eq_inner, dist_sq_eq_inner, inner_scale_scale, inner_scale_right,
    inner_sum_self, inner_self_sum]
  push_cast
  ring

end Filtration2.FiltrationCalculus
end AuxiliaryTheory
