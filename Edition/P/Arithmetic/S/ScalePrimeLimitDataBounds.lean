/- Reading edition
Uses the interval from J¹⁰ to 2J¹⁰ for selected primes to establish the required limit
data properties, including invariance under coordinatewise multiplication by units.
-/

import P.Arithmetic.F.FrameApproximationScaleData

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.scaleParams.Setup2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

private theorem primeInterval_mem_bounds2 {J : ℝ} (hIndexJ : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primeInterval J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem prime_frame_properties : PrimeIntervalLocalLaws := by
  intro A d n W P hP
  have hIndexJ : (0 : ℝ) ≤ W.J := by linarith [W.special_linear.powerBound3]
  obtain ⟨h, h'⟩ := primeInterval_mem_bounds2 hIndexJ hP
  obtain ⟨𝒥, hFamilySpec, -⟩ := W.hScheme2.spanningFamily
  have eq := (hFamilySpec P h h').2
  have B := W.frameApproximation P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact schemeTensor_bound (𝒥 P h h') (ceilLogPow W.b W.t) (eta_of_scale_bounds W.hScheme2.hLogLarge) fun x hx =>
      ⟨(W.hScheme2.mem x hx).1, (W.hScheme2.mem x hx).2.trans (by exact_mod_cast log_pow_le_ceil)⟩
  · refine (B.controlled_approx_of_same_point E a hE).trans (le_of_eq ?_)
    simp only [Setup2.gramScale]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end ArithmeticCore.E.scaleParams.Setup2
