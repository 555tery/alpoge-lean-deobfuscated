/- Reading edition
Combines finite and infinite place sum identities to show that extending the number field
multiplies projective logarithmic height by the extension degree.
-/

module
public import P.Arithmetic.C.CenteredHeightAndPlaceSumStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
open NumberField Height Module

namespace heightExtensionFromPlaceSums

theorem iSup_abs_pos_of_ne_zero {K : Type} [Field K] {ι : Type} [Finite ι] (v : AbsoluteValue K ℝ) {x : ι → K}
    (hx : x ≠ 0) : 0 < ⨆ i, v (x i) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (v.pos hj) (Finite.le_ciSup_of_le j le_rfl)

theorem log_height_eq_sum_places3 {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {x : ι → K}
    (hx : x ≠ 0) : logHeight x = ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (x i)) +
      ∑ᶠ w : FinitePlace K, Real.log (⨆ i, w (x i)) := by
  have hSupPos : ∀ v : InfinitePlace K, 0 < ⨆ i, v (x i) := fun v => iSup_abs_pos_of_ne_zero v.1 hx
  have hfin : ∀ w : FinitePlace K, 0 < ⨆ i, w (x i) := fun w => iSup_abs_pos_of_ne_zero w.1 hx
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hSupPos v) _).ne'
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) hfin).ne',
    Real.log_prod fun v _ => (pow_pos (hSupPos v) _).ne', Real.log_finprod hfin]
  simp [Real.log_pow]

end heightExtensionFromPlaceSums

open heightExtensionFromPlaceSums in
theorem height_extension_of_place_sums : heightExtensionFromPlaceSums := by
  intro hA hF F L _ _ _ _ _ ι _ x
  by_cases hx : x = 0
  · subst hx
    simp
  have hy : (fun i => algebraMap F L (x i)) ≠ 0 := by
    intro h
    apply hx
    funext i
    exact (algebraMap F L).injective (by simpa using congrFun h i)
  rw [log_height_eq_sum_places3 hy, log_height_eq_sum_places3 hx, hF F L x hx, mul_add,
    ← hA F L fun v => Real.log (⨆ i, v (x i))]
  simp [InfinitePlace.comap_apply]

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
