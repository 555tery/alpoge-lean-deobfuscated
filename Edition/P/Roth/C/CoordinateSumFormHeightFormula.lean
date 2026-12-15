/- Reading edition
Shows that the binary coordinate-sum linear forms have unit infinite and finite place
norms and hence zero form height, simplifying their combined height-discriminant quantity
to one plus the log discriminant.
-/

module
public import P.Roth.Z.ZeroSumProximityAndBoundDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem sum_coordinate_forms_eq_zero_or_one (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    sumAndCoordinateForms (K := K) n r j = 0 ∨ sumAndCoordinateForms (K := K) n r j = 1 := by
  unfold sumAndCoordinateForms
  split_ifs <;> simp

private theorem infinite_norm_cons_one_of_zero_or_one (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : infiniteNorm2 w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold infiniteNorm2
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem finite_norm_cons_one_of_zero_or_one (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : finiteNorm2 v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold finiteNorm2
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem form_height_sum_coordinate_forms (n : ℕ) (r : Fin (n + 1)) : formHeight2 (sumAndCoordinateForms (K := K) n r) = 0 := by
  unfold formHeight2 affineHeight2 relativeLogHeight2
  simp [infinite_norm_cons_one_of_zero_or_one _ _ (sum_coordinate_forms_eq_zero_or_one (K := K) n r),
    finite_norm_cons_one_of_zero_or_one _ _ (sum_coordinate_forms_eq_zero_or_one (K := K) n r)]

theorem sum_coordinate_forms_discriminant_identity : sumCoordinateFormsDiscriminantIdentity := by
  intro K _ _ n
  have h : listHeight2 (sumAndCoordinateForms (K := K) n) = 0 := by
    unfold listHeight2
    simp [form_height_sum_coordinate_forms]
  unfold hhNonneg2
  rw [h, add_zero]

end ArithmeticCore.Roth2.Subspace2
