/- Reading edition
Shows that at every prime in the window the scale combination satisfies prime-power
combination laws, spread bounds, closeness to its companion combination and invariance
under unit rescaling.
-/

import P.ExplicitBounds.E.ExplicitScaleAndFrameErrorData

open scoped NNReal
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

def ScaleCombinationLaws : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : ScaleFrameData d n),
  ∀ P ∈ scalePrimes W.scale,
  PrimePowerCombinationLaws (W.spanningFamily P) (ackermannBound2 W.scale W.sizeSet) (linearBudget W.scale W.sizeSet)
    (ceilLogPow W.exponent3 W.scale) ∧
  CoordinateModels.IsAdmissibleZeta (W.frame2 P) (CoordinateModels.intervalFirstMomentSum (etaOfScale W.scale) W.sizeSet) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n))
    (a : σ × Fin n → ℝ≥0), Uniform2 (fun ω α => E α ω) →
    dist (W.frame2 P E a) (W.spanningFamily P E a) ≤ W.frameApproximationError * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), Uniform2 (fun ω α => E α ω) →
    W.spanningFamily P (fun α ω => β α * E α ω) a = W.spanningFamily P E a

theorem scale_combination_laws : ScaleCombinationLaws := by
  intro A d n W P hP
  have hP' := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  have h₀ : (0 : ℝ) ≤ 2 * W.scale ^ 10 := by positivity
  have hlo : W.scale ^ 10 ≤ (P : ℕ) := Nat.ceil_le.1 hP'.1
  have hhi : ((P : ℕ) : ℝ) ≤ 2 * W.scale ^ 10 := (Nat.le_floor_iff h₀).1 hP'.2
  obtain ⟨𝒥, hIntervalSpec, -⟩ := W.scaleHyp.spanningFamily
  have hIntervalRight := (hIntervalSpec P hlo hhi).2
  have hSplitExact := W.frameApproximation P hlo hhi
  refine ⟨?_, hSplitExact.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [hIntervalRight]
    exact schemeTensor_bound _ _ (eta_of_scale_bounds W.scaleHyp.hLogLarge) fun x hx =>
      ⟨(W.scaleHyp.mem x hx).1, (W.scaleHyp.mem x hx).2.trans log_pow_le_ceil⟩
  · refine (hSplitExact.controlled_approx_of_same_point E a hE).trans_eq ?_
    rw [ScaleFrameData.frameApproximationError]
    push_cast
    ring
  · rw [hIntervalRight]
    exact (𝒥 P hlo hhi).unit E _ β hE

end ArithBounds
