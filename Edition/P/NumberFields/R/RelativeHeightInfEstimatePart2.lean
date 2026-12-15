/- Reading edition
Proves that relative heights to an intersection are subadditive and bounds a modular
relative height by one over a join. Uses lift intersection compatibility to bound the
scalar relative height into U ⊓ U′.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart2

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace RelHeightInf
variable {T : Closed2}

theorem rel_inf_right_le2 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle X (X ⊓ Y') _).trans ?_
  rw [T.rel_refl, add_comm]
  exact add_le_add (T.rel_inf_le X Y Y') le_rfl

theorem rel_sup_inf_le_rel_of_modular {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (val_sup_add_val_inf2 : T.rel B W + T.rel (S ⊓ S') W = T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.rel_add_rel_eq_rel_sup_add_rel_inf (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.rel_sup_left, T.rel_sup_left, ← sup_sup_distrib_right, T.rel_sup_left,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.rel_sup_left, ← val_sup_add_val_inf2, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.rel_mono_left le W)
  have hKey := T.rel_triangle B (S ⊔ S') W
  rw [key, add_comm] at hKey
  exact (ENNReal.add_le_add_iff_right fin).1 hKey

end RelHeightInf

open RelHeightInf in
theorem rel_height_inf_of_summable (hb : LiftInfCompat) (h : JoinDefectSummable) : RelHeightInf := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.rel_scalar ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * FiniteRankModel.size2 S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (FiniteRankModel.dim_nonneg S)
  have val_sup_add_val_inf2 : (A.B.pl ℓ).T.rel (A.B.placeImage ℓ (U ⊔ U')) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.placeImage ℓ U ⊓ A.B.placeImage ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.placeImage ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.placeImage ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, FiniteRankModel.dim_sup_add_dim_inf]
  have hRelSub : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.placeImage ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top) ((A.B.pl ℓ).T.rel_anti_right _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.rel_triangle (A.B.placeImage ℓ V)
      ((A.B.placeImage ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.placeImage ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (rel_inf_right_le2 _ _ _) (rel_sup_inf_le_rel_of_modular ((A.B.placeImage ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) val_sup_add_val_inf2)))
  rw [← hb A ℓ U U'] at bound
  unfold ArithmeticModel2.frobeniusRelativeValue ArithmeticModel2.localJoinDefect
  rw [← ENNReal.toReal_add (hRelSub _ _) (hRelSub _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hRelSub _ _, hRelSub _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hRelSub _ _, hRelSub _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
