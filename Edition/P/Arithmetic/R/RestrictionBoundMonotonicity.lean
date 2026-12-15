/- Reading edition
Shows that a bound for reindexed coordinates and matrix columns implies the corresponding
bound for the original data at any smaller threshold.
-/

import P.Arithmetic.T.TangentSystemHeightIteration

namespace ArithmeticCore.UniformExplicitBoundsForm

theorem height_witness_bound_mono : TangentHeightMonotonicity := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum, fun C hC2 => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C hC2).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C hC2).2 w fun a l => hw a (f l)

end ArithmeticCore.UniformExplicitBoundsForm
