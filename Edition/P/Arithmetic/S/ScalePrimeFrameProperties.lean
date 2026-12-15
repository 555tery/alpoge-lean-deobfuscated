/- Reading edition
Derives prime-power combination laws, spread, a distance comparison between frames, and
invariance under coordinatewise multiplication by units for primes in the scale interval.
-/

import P.Arithmetic.P.PlainLimitSystemRequirements

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.ScaleApproximation.Setup2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

private theorem scale_prime_interval_bounds {J : ℝ} (hIndexJ : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ ArithBounds.scalePrimes J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem prime_frame_properties : primeFrameProperties := by
  intro A d n W P hP
  have hIndexJ : (0 : ℝ) ≤ W.J := by linarith [W.explicitBounds.hJLarge]
  obtain ⟨h, h'⟩ := scale_prime_interval_bounds hIndexJ hP
  obtain ⟨𝒥, hFamilySpec, -⟩ := W.scaleHyp.spanningFamily
  have eq := (hFamilySpec P h h').2
  have B := W.frameApproximation P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact schemeTensor_bound (𝒥 P h h') (ceilLogPow W.b W.t) (eta_of_scale_bounds W.scaleHyp.hLogLarge) fun x hx =>
      ⟨(W.scaleHyp.mem x hx).1, (W.scaleHyp.mem x hx).2.trans (by exact_mod_cast log_pow_le_ceil)⟩
  · refine (B.controlled_approx_of_same_point E a hE).trans (le_of_eq ?_)
    simp only [Setup2.frameDistanceFactor]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end ArithmeticCore.E.ScaleApproximation.Setup2
