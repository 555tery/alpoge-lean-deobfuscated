/- Reading edition
Shows that maps of finite families preserve locality and uses self-adaptation at zero
error to establish the single-step contraction reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.Arithmetic.I.InfiniteDepthScalingLawAssemblyPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

private theorem is_adapted_refl_zero2 {σ : Type} [Fintype σ] (Z : σ → IntegerObservable) : IsAdapted Z Z 0 := by
  simp [IsAdapted, PrimeCoordinates.prob]

private theorem loc_map_family {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → IntegerObservable)
    (hDataZ : ∀ α, PrimeCoordinates.Loc (Z α)) (β : τ) : PrimeCoordinates.Loc (map_mem2 φ Z β) :=
  (PrimeCoordinates.Loc.stack hDataZ).comp fun v => φ v β

theorem single_step_contraction_reduction : singleStepContractionStatement := by
  intro X _ _ _ σ _ Z pt hDataZ
  obtain ⟨-, -, -, -, hEval, -, -, -, -, hCompAux, hComp, -, -, -, -, -, -, -, -, -, -, -, -, hLocal, hInput,
    -, -, -, -, -⟩ := E.InfiniteDepthScaling.infinite_depth_scaling_laws.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact is_adapted_refl_zero2 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : IsAdapted (renameFamily2 g (renameFamily2 g' Z)) (renameFamily2 g (map_mem2 φ' Z)) p' :=
        hCompAux _ _ _ g (fun α => (hDataZ α).rename2 g') (loc_map_family φ' Z hDataZ) hg'
      have h2 : IsAdapted (map_mem2 φ' (renameFamily2 g Z)) (map_mem2 φ' (map_mem2 φ Z)) p :=
        hEval (renameFamily2 g Z) (map_mem2 φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact hInput _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ hDelta ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • hDelta) hDelta ≤ dist (g • hDelta) (g • pt) + (dist (g • pt) pt + dist pt hDelta) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist hDelta pt + (dist (g • pt) pt + dist pt hDelta) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt hDelta := by rw [dist_comm hDelta pt]; linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
