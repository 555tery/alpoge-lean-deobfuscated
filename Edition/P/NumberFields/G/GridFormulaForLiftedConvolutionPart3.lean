/- Reading edition
Identifies the convolution defect at a real parameter with a lifted index at the rounded
grid position and integrates to obtain a finite sum formula.
-/

import P.NumberFields.L.LiftedConvolutionEstimateConditionsPart3

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace MapVectorGridSumFormula
variable {A : LocalExpansionData} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}

theorem lift_inf2 (S S' : A.M.Sub Unit) : A.B.placeImage ℓ (S ⊓ S') = A.B.placeImage ℓ S ⊓ A.B.placeImage ℓ S' := by
  have h := A.B.frobeniusLift_comap ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : intMatrixCast A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SubmoduleModel.Sub.comap_one] using h

theorem lift_bot : A.B.placeImage ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.embeddingEq, (A.bracket2 ℓ).lift_bot]

theorem canonicalLift_bot : canonicalLift (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => lift_bot ℓ)

theorem canonicalLift_monotone : Monotone (canonicalLift : A.M.Sub Unit → LocalLiftPair A) := fun _ _ h => ⟨h, fun ℓ => (A.B.placeImage ℓ).mono h⟩

theorem canonicalLift_preserves_bounds {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : LatticeConvolution.BoundedFiltration r Y) :
    LatticeConvolution.BoundedFiltration r fun j => canonicalLift (Y j) :=
  ⟨canonicalLift_monotone.comp_antitone hY.anti, fun j => canonicalLift_monotone (hY.top j), fun j hj => by rw [hY.bot j hj, canonicalLift_bot]⟩

theorem liftedConvolution_fst {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (liftedConvolution r Y Z i).1 = LatticeConvolution.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : LocalLiftPair A => a.1) (fun _ _ => rfl) rfl

theorem liftedConvolution_snd {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (liftedConvolution r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.placeImage ℓ (Y j ⊓ Z (i - j)) := by
  simp only [lift_inf2]
  exact Finset.apply_sup_eq_sup_comp (fun a : LocalLiftPair A => a.2 ℓ) (fun _ _ => rfl) rfl

def convolutionDefectAt (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.B.placeImage ℓ (y.step a ⊓ z.step (c - a)))

theorem convolution_defect_eq_integral (y z : A.M.F) : A.B.mapVector ℓ y z = ∫ c, (convolutionDefectAt ℓ y z c).toReal := rfl

theorem convolution_defect_at_eq_lifted_index (hδ : 0 < δ) (hy : GridBounded y δ R) (hz : GridBounded z δ R) (c : ℝ) : convolutionDefectAt ℓ y z c =
    (liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [convolutionDefectAt, LocalLiftPair.index, liftedConvolution_fst, ← hy.box_step_eq_discrete_conv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.bracket2 ℓ).T.rel_anti_right _ (Finset.sup_le fun a _ => ?_))
  · simp only [liftedConvolution_snd, Finset.sup_image, Function.comp_def, hz.step_sub_grid_eq_ceil_sub hδ, le_refl]
  · refine ((A.B.placeImage ℓ).mono (hy.inf_step_le_rounded_inf hδ c a)).trans ?_
    rw [hz.step_sub_grid_eq_ceil_sub hδ, lift_inf2]
    exact (LatticeConvolution.inf_le_conv (canonicalLift_preserves_bounds (hy.sample_bounds_and_top hδ le_rfl).1) (canonicalLift_preserves_bounds (hz.sample_bounds_and_top hδ le_rfl).1).anti _ _).2 ℓ

end MapVectorGridSumFormula

open MapVectorGridSumFormula in
theorem map_vector_grid_sum_formula : MapVectorGridSumFormula := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.sample_bounds_and_top hδ le_rfl
  obtain ⟨hzBound, hz'⟩ := hz.sample_bounds_and_top hδ le_rfl
  simp only [convolution_defect_eq_integral, convolution_defect_at_eq_lifted_index ℓ hδ hy hz]
  refine integral_ceil_div_eq_sum hδ (fun i => ((liftedConvolution _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.bracket2 ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((LatticeConvolution.inf_le_conv (canonicalLift_preserves_bounds hY) (canonicalLift_preserves_bounds hzBound).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.placeImage ℓ).mono (le_top.trans hy'.ge))
      ((A.B.placeImage ℓ).mono (le_top.trans (hz'.ge.trans (hzBound.anti (by omega)))))
  · rw [liftedConvolution_fst, LatticeConvolution.conv_eq_bot_of_two_mul_lt hzBound (not_le.1 h), lift_bot]
    exact bot_le

end ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
