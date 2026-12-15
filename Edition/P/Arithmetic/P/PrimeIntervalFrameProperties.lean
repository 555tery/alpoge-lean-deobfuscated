/- Reading edition
Uses prime interval bounds and scale growth assumptions to establish frame properties
including invariance under coordinatewise multiplication by units.
-/

import P.Arithmetic.P.PrimeSelectionInPowerIntervals

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Setup2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

theorem primeIntervalLocalLaws_holds : PrimeIntervalZetaLaws := by
  intro A d n W P hP
  have hJNonneg : (0 : ℝ) ≤ W.J := by linarith [W.special_linear.powerBound3]
  obtain ⟨-, h, h'⟩ := primeInterval_mem_bounds hJNonneg hP
  obtain ⟨𝒥, hFamilySpec, -⟩ := W.hScheme2.spanningFamily
  have eq := (hFamilySpec P h h').2
  have B := W.frameApproximation P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact schemeTensor_bound (𝒥 P h h') (ceilLogPow W.b W.J) (eta_of_scale_bounds W.hScheme2.hLogLarge) fun x hx =>
      ⟨(W.hScheme2.mem x hx).1, (W.hScheme2.mem x hx).2.trans (by exact_mod_cast log_pow_le_ceil)⟩
  · refine (B.controlled_approx_of_same_point E a hE).trans (le_of_eq ?_)
    simp only [Setup2.gramScale]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end ArithmeticCore.E.Setup2
