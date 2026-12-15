/- Reading edition
Transfers a three-term ENNReal inequality to real parts under finiteness and shows scalar
relative heights are finite. Combines the triangle rule for relative heights to bound the
height from U ⊔ U′ by its parts plus a join defect.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart2

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.NumberFields.BoxEstimates

namespace RelHeightSup

theorem toReal_le_add_three {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem rel_frobeniusLift_sup_op_ne_top {A₀ : ArithmeticModel} {F : Type} [Field F] [NumberField F] (B : ArithmeticModel2 A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.placeImage ℓ U) (B.placeImage ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (MeasuredSystem2.rel_anti_right _ _ le_sup_right)
  rw [B.rel_scalar ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end RelHeightSup

open RelHeightSup in
theorem rel_height_sup_of_summable : JoinDefectSummable → RelHeightSup := by
  intro h A ℓ a U U' V ha hU hU'
  unfold ArithmeticModel2.frobeniusRelativeValue ArithmeticModel2.localJoinDefect
  exact toReal_le_add_three (LocalRelations.rel_le_add_add_rel_sup _ _ _ _)
    (rel_frobeniusLift_sup_op_ne_top A.B ℓ ha U V) (rel_frobeniusLift_sup_op_ne_top A.B ℓ ha U' V) ((h A U U' hU hU').1 ℓ)

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
