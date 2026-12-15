/- Reading edition
Shows that a matrix over a field with trivial kernel admits a square submatrix using all
columns and having nonzero determinant.
-/

import Mathlib

namespace PeriodLatticeRealization

open Matrix

theorem exists_submatrix_det_ne_zero_of_injective2 {K α β : Type} [Field K] [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β K} (h : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ I : β → α, (A.submatrix I id).det ≠ 0 := by
  classical
  by_contra! hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (hn I)

end PeriodLatticeRealization
