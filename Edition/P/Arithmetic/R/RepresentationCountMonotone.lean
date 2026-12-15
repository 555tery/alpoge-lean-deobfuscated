/- Reading edition
Proves that the number of quadruples from a finite integer set with prescribed sum and sum
of cubes can only grow when the set is enlarged.
-/

module
public import P.Arithmetic.E.EighthMomentForCubicWeylSums

@[expose] public section

namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting

theorem count_mono_of_subset_holds : cubicCountMonotone := by
  intro I I' s c h
  unfold repCount
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Fintype.piFinset_subset _ _ fun _ => h))

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
