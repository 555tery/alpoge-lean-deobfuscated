/- Reading edition
Recovers each coordinate as a selected product of entries from pairs consisting of a
coordinate and one to establish a height comparison.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
open Height

namespace CoordinateHeightByPairHeights

def distinguishedCoordinateTag {τ : Type} [DecidableEq τ] (u : τ) : τ → Fin 2 := fun t => if t = u then 0 else 1

theorem prod_selected_entries_eq_coord {F : Type} [Field F] {τ : Type} [Fintype τ] [DecidableEq τ] (z : τ → F) (u : τ) :
    ∏ t, ![z t, 1] (distinguishedCoordinateTag u t) = z u := by
  rw [Finset.prod_eq_single u]
  · simp [distinguishedCoordinateTag]
  · intro t _ ht
    simp [distinguishedCoordinateTag, ht]
  · simp

end CoordinateHeightByPairHeights

open CoordinateHeightByPairHeights in
theorem coordinate_height_le_sum_pair_heights : CoordinateHeightByPairHeights := by
  intro F _ _ τ _ z _ _
  classical
  have hx : ∀ t, (![z t, 1] : Fin 2 → F) ≠ 0 := fun t h => by
    simpa using congrFun h 1
  have hz : z = (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ distinguishedCoordinateTag := by
    funext u
    exact (prod_selected_entries_eq_coord z u).symm
  calc logHeight z = logHeight ((fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ distinguishedCoordinateTag) := by rw [← hz]
    _ ≤ logHeight (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) := logHeight_comp_le _ _
    _ = ∑ t, logHeight ![z t, 1] := logHeight_fun_prod_eq hx

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
