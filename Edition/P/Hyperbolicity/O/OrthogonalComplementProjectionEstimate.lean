/- Reading edition
Bounds the squared distance to the orthogonal complement of a submodule using a uniform
squared inner product estimate on that submodule.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

open scoped InnerProductSpace

namespace ArithmeticCore.Hyperbolic2.OrthogonalProjectionBounds

theorem sub_orthogonal_projection_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (V : Submodule ℂ E) (x : E) (c : ℝ) (hc : 0 ≤ c) (h : ∀ w ∈ V, ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ c * ‖w‖ ^ 2) :
    ‖x - (Vᗮ.starProjection x)‖ ^ 2 ≤ c := by
  set u := x - Vᗮ.starProjection x with huDef
  have hu : u ∈ Vᗮᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have huClosure : u ∈ V.topologicalClosure := by
    rwa [Submodule.orthogonal_orthogonal_eq_closure] at hu
  have hClosedSet : IsClosed {w : E | ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ c * ‖w‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have huInnerLe : ‖⟪u, x⟫_ℂ‖ ^ 2 ≤ c * ‖u‖ ^ 2 := by
    have hsub : (V : Set E) ⊆ {w : E | ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ c * ‖w‖ ^ 2} := fun w hw => h w hw
    have := closure_minimal hsub hClosedSet
    exact this (by rw [← Submodule.topologicalClosure_coe]; exact huClosure)
  have hOrthInner : ⟪u, Vᗮ.starProjection x⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem Vᗮ x) hu
  have hInnerNormSq : ⟪u, x⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have : ⟪u, u⟫_ℂ = ⟪u, x⟫_ℂ - ⟪u, Vᗮ.starProjection x⟫_ℂ := by
      rw [huDef, inner_sub_right]
    rw [hOrthInner, sub_zero] at this
    rw [← this, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [hInnerNormSq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at huInnerLe
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
  · rw [← h0]; simpa using hc
  · have h2 : 0 < ‖u‖ ^ 2 := by positivity
    nlinarith
end ArithmeticCore.Hyperbolic2.OrthogonalProjectionBounds
