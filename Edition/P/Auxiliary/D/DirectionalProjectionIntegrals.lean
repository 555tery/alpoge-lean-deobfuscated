/- Reading edition
Integrates directional projections and their absolute values, computes the full-period
integral of a two-point maximum, and derives comparison bounds for half support integrals.
-/

module

public import P.Auxiliary.P.PlanarProjectionAndSupportFunctions

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarSupport

theorem integral_directional_projection (p : EuclideanPlane) (a b : ℝ) :
    ∫ θ in a..b, directionalProjection θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  unfold directionalProjection
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]

theorem integral_projection_full_period (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..2 * π, directionalProjection θ p = 0 := by
  simp [integral_directional_projection]

theorem integral_projection_zero_pi (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..π, directionalProjection θ p = 2 * p 1 := by
  rw [integral_directional_projection]; simp; ring

theorem integral_projection_pi_two_pi (p : EuclideanPlane) : ∫ θ in π..2 * π, directionalProjection θ p = -(2 * p 1) := by
  rw [integral_directional_projection]; simp; ring

theorem exists_projection_sine_phase (d : EuclideanPlane) : ∃ φ : ℝ, ∀ θ, directionalProjection θ d = ‖d‖ * sin (θ - φ) := by
  let z : ℂ := ⟨d 1, -d 0⟩
  have hz : ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, plane_norm_eq_sqrt]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1 : ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2 : ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, directionalProjection]
  linear_combination -sin θ * h1 + cos θ * h2

theorem integral_abs_projection_half_period (d : EuclideanPlane) (a : ℝ) : ∫ θ in a..a + π, |directionalProjection θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := exists_projection_sine_phase d
  have hper : Function.Periodic (fun θ => |directionalProjection θ d|) π := fun θ => by
    simp only [directional_projection_add_pi, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have hIntegralEq : ∫ θ in φ..φ + π, |directionalProjection θ d| = ∫ θ in φ..φ + π, ‖d‖ * sin (θ - φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [hIntegralEq, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring

theorem integral_max_projection_half_period (p q : EuclideanPlane) (a : ℝ) :
    ∫ θ in a..a + π, max (directionalProjection θ p) (directionalProjection θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have hmax : ∀ θ, max (directionalProjection θ p) (directionalProjection θ q) = (directionalProjection θ (p +
      q) + |directionalProjection θ (p - q)|) / 2 := fun θ => by
    rw [directional_projection_add, directional_projection_sub]
    rcases le_total (directionalProjection θ p) (directionalProjection θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((continuous_projection_angle _).intervalIntegrable _ _)
    ((continuous_projection_angle _).abs.intervalIntegrable _ _), integral_abs_projection_half_period,
        integral_directional_projection, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring

theorem integral_max_projection_full_period (p q : EuclideanPlane) :
    ∫ θ in (0 : ℝ)..2 * π, max (directionalProjection θ p) (directionalProjection θ q) = 2 * dist p q := by
  have hc : Continuous fun θ => max (directionalProjection θ p) (directionalProjection θ q) :=
    (continuous_projection_angle p).max (continuous_projection_angle q)
  have h1 := integral_max_projection_half_period p q 0
  have h2 := integral_max_projection_half_period p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring

theorem twice_half_support_split {K : Set EuclideanPlane} (hK : IsBounded K) (a : ℝ) :
    2 * halfSupportIntegral2 K = (∫ θ in a..a + π, supportFunction K θ) + ∫ θ in a + π..a + π + π, supportFunction K θ := by
  have hc := continuous_supportFun hK
  have h := (support_periodic K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), halfSupportIntegral2, h, add_assoc,
    ← two_mul π]
  ring

theorem twice_half_support_eq_width_integral {K : Set EuclideanPlane} (hK : IsBounded K) :
    2 * halfSupportIntegral2 K = ∫ θ in (0 : ℝ)..0 + π, (supportFunction K θ + supportFunction K (θ + π)) := by
  have hc := continuous_supportFun hK
  rw [twice_half_support_split hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (supportFunction K) π]

theorem interval_integral_mono_of_continuous {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem interval_integral_congr_on_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)

theorem const_mul_length_le_integral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using interval_integral_mono_of_continuous hab continuous_const hf h

theorem half_support_le_of_projection_error {K K' : Set EuclideanPlane} (hK : IsBounded K) (hK' : IsBounded K')
    (p : EuclideanPlane) (δ : ℝ)
    (h : ∀ θ, supportFunction K θ ≤ supportFunction K' θ + directionalProjection θ p + δ) : halfSupportIntegral2 K ≤
        halfSupportIntegral2 K' + π * δ := by
  have hc := continuous_supportFun hK'
  have hp := continuous_projection_angle p
  have hint := interval_integral_mono_of_continuous two_pi_pos.le (continuous_supportFun hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), integral_projection_full_period,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold halfSupportIntegral2
  linarith

theorem half_support_sub_le_of_support_sub_le {A B C D : Set EuclideanPlane} (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hD : IsBounded D) (h : ∀ θ, supportFunction A θ - supportFunction B θ ≤ supportFunction C θ - supportFunction D θ) :
        halfSupportIntegral2 A - halfSupportIntegral2 B ≤ halfSupportIntegral2 C - halfSupportIntegral2 D := by
  have hint := interval_integral_mono_of_continuous two_pi_pos.le ((continuous_supportFun hA).fun_sub (continuous_supportFun hB))
    ((continuous_supportFun hC).fun_sub (continuous_supportFun hD)) fun θ _ => h θ
  rw [integral_sub ((continuous_supportFun hA).intervalIntegrable _ _) ((continuous_supportFun hB).intervalIntegrable _ _),
    integral_sub ((continuous_supportFun hC).intervalIntegrable _ _) ((continuous_supportFun hD).intervalIntegrable _ _)] at hint
  unfold halfSupportIntegral2
  linarith

end AuxiliaryTheory.PlanarValuation.PlanarSupport
