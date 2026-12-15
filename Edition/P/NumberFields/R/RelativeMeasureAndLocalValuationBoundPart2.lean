/- Reading edition
Splits relative measure along nested subobjects and bounds a local contribution by the
normalized valuation of the norm times the relative measure.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart2

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory

namespace RelHeightUpper

theorem rel_split_of_le {T : Closed2} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X) (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.rel_sup_left X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W), T.rel_sup_left Y W,
    sup_comm X W, T.rel_sup_eq_right_of_le (le_sup_right : W ≤ Y ⊔ W) X]

end RelHeightUpper

theorem rel_height_le_val_mul : RelHeightUpper := by
  intro A ℓ a U U' ha
  have hY : A.B.placeImage ℓ (U ⊓ U') ≤ A.B.placeImage ℓ U := (A.B.placeImage ℓ).mono inf_le_left
  have hY' : A.B.placeImage ℓ (U ⊓ U') ≤ A.B.placeImage ℓ U' := (A.B.placeImage ℓ).mono inf_le_right
  have split := RelHeightUpper.rel_split_of_le hY (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.bracket2 ℓ).T.o)
  rw [A.B.rel_scalar ℓ a U ha, A.B.rel_scalar ℓ a _ ha] at split
  have finite : (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U)
      (A.B.placeImage ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.bracket2 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg nonneg (FiniteRankModel.dim_nonneg _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (FiniteRankModel.dim_nonneg _))] at real
  calc A.B.frobeniusRelativeValue ℓ a U U'
      ≤ ((A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U)
          (A.B.placeImage ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.bracket2 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.bracket2 ℓ).T.rel_anti_right _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ValuedLattice.rel U U' := by
        rw [ValuedLattice.rel, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, mul_sub]
        linarith

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
