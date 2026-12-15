/- Reading edition
Uses integer matrix maps and stacked submodules to bound the summed reduction defect at
each convolution step by the dimension times its Frobenius lift defect.
-/

import P.NumberFields.I.IntegerStepBoxDefectConditionsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Box
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace ReductionConvolutionStepBound

theorem map_int_matrix_cast_reduction (A : LocalExpansionData) (π : A.pairConsistencyIndicator) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (intMatrixCast (𝓞 A.F) t).map π.upper_companion = intMatrixCast _ t := by
  ext k i
  simp

theorem int_matrix_cast_to_field (A : LocalExpansionData) {ι κ : Type} (t : Matrix κ ι ℤ) : toFieldMatrix (intMatrixCast (𝓞 A.F) t) = intMatrixCast A.F t := by
  ext k i
  simp

theorem map_reduction_le_reduction_map (A : LocalExpansionData) (π : A.pairConsistencyIndicator) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (intMatrixCast _ t) ≤ A.B.red π (S.map (intMatrixCast A.F t)) := by
  simpa only [map_int_matrix_cast_reduction, int_matrix_cast_to_field] using A.B.red_sub2 π (intMatrixCast (𝓞 A.F) t) S

theorem map_frobenius_lift_le (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.placeImage ℓ S).map t ≤ A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) := by
  simpa only [A.B.op_intMatrix, int_matrix_cast_to_field] using A.B.op_sub ℓ (intMatrixCast (𝓞 A.F) t) S

theorem int_matrix_cast_coordinate_matrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : intMatrixCast R (coordinateMatrix ℤ f) = coordinateMatrix R f :=
  coordinateMatrix_map (Int.castRingHom R) f

theorem int_cast_coordinate_matrix_transpose (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    intMatrixCast R (coordinateMatrix ℤ f).transpose = (coordinateMatrix R f).transpose := by
  rw [← int_matrix_cast_coordinate_matrix R]
  rfl

theorem int_matrix_cast_ones_row (R : Type) [CommRing R] (J : Type) :
    intMatrixCast R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one

theorem red_stack_le_stack_red (A : LocalExpansionData) (π : A.pairConsistencyIndicator) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (SubmoduleModel.Sub.stack S) ≤ SubmoduleModel.Sub.stack fun j => A.B.red π (S j) := by
  rw [SubmoduleModel.Sub.stack_eq_inf_comap fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => SubmoduleModel.Sub.map_le_iff_le_comap3.1 ?_
  have h := map_reduction_le_reduction_map A π (coordinateMatrix ℤ fun i : Unit => (i, j)) (SubmoduleModel.Sub.stack S)
  rw [int_matrix_cast_coordinate_matrix, int_matrix_cast_coordinate_matrix] at h
  refine h.trans ((A.B.red π).mono (SubmoduleModel.Sub.map_le_iff_le_comap3.2 ?_))
  rw [SubmoduleModel.Sub.stack_eq_inf_comap S]
  exact Finset.inf_le (Finset.mem_univ j)

theorem frobenius_lift_le_map_stack (A : LocalExpansionData) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.placeImage ℓ (S j) ≤ (A.B.placeImage ℓ (SubmoduleModel.Sub.stack S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (coordinateMatrix ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, coordinateMatrix]
  have inc : (S j).map (intMatrixCast A.F (coordinateMatrix ℤ fun i : Unit => (i, j)).transpose) ≤ SubmoduleModel.Sub.stack S := by
    rw [int_cast_coordinate_matrix_transpose]
    exact SubmoduleModel.Sub.map_coordinate_le_stack S j
  have key := SubmoduleModel.Sub.map_mono2 (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((map_frobenius_lift_le A ℓ _ (S j)).trans ((A.B.placeImage ℓ).mono inc))
  rwa [SubmoduleModel.Sub.map_map2, one, SubmoduleModel.Sub.map_one2] at key

theorem sum_red_sup_rel_le_finrank_mul_rel (A : LocalExpansionData) (P : Nat.Primes) (s' : Finset (A.CoordPolynomial →+* ResidueClosureWittVectors P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) :
    ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.placeImage P (s.sup S)) (s.sup fun j => A.B.placeImage P (S j)) := by
  have h := A.B.red_shift_bounds P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (SubmoduleModel.Sub.stack fun j : s => S j)
  rw [int_matrix_cast_ones_row, SubmoduleModel.Sub.map_stack_ones_eq_sup, Finset.univ_eq_attach, Finset.sup_attach s S, int_matrix_cast_ones_row] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.rel_anti_right _ ((SubmoduleModel.Sub.map_mono2 _ (red_stack_le_stack_red A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [SubmoduleModel.Sub.map_stack_ones_eq_sup, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.rel_anti_right _ (Finset.sup_le fun j hj => frobenius_lift_le_map_stack A P (fun j : s => S j) (⟨j, hj⟩ : s))

end ReductionConvolutionStepBound

open ReductionConvolutionStepBound in
theorem reduction_step_bound_of_finiteness (fin : StepDefectLogSummability) : ReductionConvolutionStepBound := by
  intro A y z R P s' i hIntA hIntB hy hz
  have step : ∀ {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y z : M.F}, LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
      (y ⊞₂ z).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (grid_bounded_one_iff_integer_step.2 hy).box_step_eq_iSup_int one_pos (grid_bounded_one_iff_integer_step.2 hz) i
  have hfin := (fin A y z R i hIntA hIntB hy hz).1 P
  rw [convolutionStepDefect, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (sum_red_sup_rel_le_finrank_mul_rel A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => FiniteRankModel.rel_ne_top _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.reduce2 ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.reduce2 ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) :=
    Finset.sup_le fun j hj => (A.reduce2 ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [LocalExpansionData.step_reduce, step hy hz, step (LocalExpansionData.bounded_by_reduce _ hy) (LocalExpansionData.bounded_by_reduce _ hz)]
  simp only [LocalExpansionData.step_reduce]
  refine (ValuedLattice.rel_anti_right _ (Finset.sup_mono_fun fun j _ => (A.reduce2 ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [ValuedLattice.rel, inf_eq_right.2 low, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, ← FiniteRankModel.rel_toReal_eq_dim_sub low]

end ArithmeticCore.NumberFields.BoxEstimates.Box
