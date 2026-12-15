/- Reading edition
Splits a relative height along an intermediate submodule and bounds a scaled difference by
two relative heights. Deduces a lower bound of the normalized valuation times the lattice
relation by a relative height plus a join defect.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart2

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory ArithmeticCore.NumberFields

namespace RelHeightLower

private theorem rel_split_of_le {T : Closed2} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.rel_sup_left B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _), T.rel_sup_left, sup_comm B,
    T.rel_sup_eq_right_of_le le_sup_right]

private theorem scaled_diff_le_rel_sum {T : Closed2} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := rel_split_of_le le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.rel_eq_zero_of_le le_sup_left
  simpa only [zero, add_zero] using LocalRelations.rel_le_add_add_rel_sup B S S' (S' ⊔ W)

end RelHeightLower

open RelHeightLower in
theorem rel_height_lower_of_summable (h : JoinDefectSummable) : RelHeightLower := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.placeImage ℓ U' ≤ A.B.placeImage ℓ (U ⊔ U') := (A.B.placeImage ℓ).monotone le_sup_right
  have hLiftLeLiftSup : A.B.placeImage ℓ U ≤ A.B.placeImage ℓ (U ⊔ U') := (A.B.placeImage ℓ).monotone le_sup_left
  have key := scaled_diff_le_rel_sum (S := A.B.placeImage ℓ U) le hc (FiniteRankModel.dim_nonneg U') (A.B.rel_scalar ℓ a (U ⊔ U') ha)
    (A.B.rel_scalar ℓ a U' ha)
  have hRelLiftSupFinite : T.rel (A.B.placeImage ℓ (U ⊔ U')) (A.B.placeImage ℓ U ⊔ A.B.placeImage ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have hRelLiftSupWFinite : T.rel (A.B.placeImage ℓ U) (A.B.placeImage ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.rel_mono_left hLiftLeLiftSup _).trans (T.rel_anti_right _ le_sup_right))
    exact (A.B.rel_scalar ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hRelLiftSupWFinite, hRelLiftSupFinite⟩),
    ENNReal.toReal_add hRelLiftSupWFinite hRelLiftSupFinite] at key
  rw [ValuedLattice.rel_eq_val_sup_sub, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]
  exact key

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
