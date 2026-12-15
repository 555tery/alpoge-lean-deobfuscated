/- Reading edition
Proves the triangle inequality for relative height away from a prime by establishing local
finiteness and summing the weighted local inequalities.
-/

import P.NumberFields.R.RelativeHeightAndFiberEstimateStatements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

variable {A₀ : ArithmeticModel} {F : Type} [Field F] [NumberField F] (B : ArithmeticModel2 A₀ F)

private theorem local_relative_quantity_ne_top (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0)
    (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.placeImage ℓ U) (B.placeImage ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (MeasuredSystem2.rel_anti_right _ _ le_sup_right)
  rw [B.rel_scalar ℓ a U ha]
  exact ENNReal.ofReal_ne_top

private theorem local_rel_height_triangle (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' targetSteps : B.M.Sub Unit) :
    B.frobeniusRelativeValue ℓ a U targetSteps ≤ B.frobeniusRelativeValue ℓ a U U' + B.frobeniusRelativeValue ℓ a U' targetSteps := by
  unfold ArithmeticModel2.frobeniusRelativeValue
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.placeImage ℓ U' ⊔ o) (B.placeImage ℓ targetSteps ⊔ o) ≤
      (B.pl ℓ).T.rel (B.placeImage ℓ U') (B.placeImage ℓ targetSteps ⊔ o) := by
    have h := MeasuredSystem2.rel_sup_le (B.pl ℓ).T.toMeasuredSystem (B.placeImage ℓ U') (B.placeImage ℓ targetSteps ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.placeImage ℓ U) (B.placeImage ℓ targetSteps ⊔ o) ≤
      (B.pl ℓ).T.rel (B.placeImage ℓ U) (B.placeImage ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.placeImage ℓ U') (B.placeImage ℓ targetSteps ⊔ o) :=
    (MeasuredSystem2.rel_triangle _ _ (B.placeImage ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (local_relative_quantity_ne_top B ℓ ha U U')
      (local_relative_quantity_ne_top B ℓ ha U' targetSteps)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨local_relative_quantity_ne_top B ℓ ha U U', local_relative_quantity_ne_top B ℓ ha U' targetSteps⟩) hle

theorem relative_height_away_triangle : RelativeHeightAwayTriangle := by
  intro A q a U U' targetSteps ha
  unfold ArithmeticModel2.relativeHeightAwayFrom
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (local_rel_height_triangle A.B ℓ ha U U' targetSteps) (Real.log_natCast_nonneg _)

end ArithmeticCore.NumberFields.BoxEstimates
