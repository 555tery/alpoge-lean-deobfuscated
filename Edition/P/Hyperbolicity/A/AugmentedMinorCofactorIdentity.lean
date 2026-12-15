/- Reading edition
Expands an augmented determinant along its first column and derives a cofactor formula for
a vector multiplied by a minor of a family in a common span.
-/

import P.Hyperbolicity.P.PolynomialTangentMapsFromMinors

noncomputable section

open Matrix

namespace ArithmeticCore.Hyperbolic2.Log2.AugmentedMinorCofactorIdentity

open ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.PolynomialTangentMaps

theorem augmented_det_expand_first_column {c P : ℕ} (G : Fin (c + 1) → ComplexVec P) (β : Fin (c + 1) → Fin P) (l : Fin P)
    (w : ComplexVec P) :
    (augmentedMinorMatrix3 G (Fin.cons l β) w).det = w l * (Matrix.of fun a b => G a (β b)).det +
      ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (augmentedMinorMatrix3 (fun a' => G (a.succAbove a')) β w).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (augmentedMinorMatrix3 G (Fin.cons l β) w).submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of fun a b => G a (β b) := by
    ext x y
    simp [augmentedMinorMatrix3, Fin.succAbove_zero]
  have hs : ∀ a : Fin (c + 1), (augmentedMinorMatrix3 G (Fin.cons l β) w).submatrix a.succ.succAbove Fin.succ =
      augmentedMinorMatrix3 (fun a' => G (a.succAbove a')) β w := by
    intro a
    ext x y
    refine Fin.cases ?_ (fun x => ?_) x
    · simp [augmentedMinorMatrix3]
    · simp [augmentedMinorMatrix3, Fin.succ_succAbove_succ]
  simp only [h0, hs]
  simp [augmentedMinorMatrix3, Fin.val_succ]

theorem minor_smul_eq_sum_cofactors {c P : ℕ} (G : Fin (c + 1) → ComplexVec P) (β : Fin (c + 1) → Fin P)
    (s : Fin (c + 1) → ComplexVec P) (w : ComplexVec P) (hG : ∀ a, G a ∈ Submodule.span ℂ (Set.range s))
    (hw : w ∈ Submodule.span ℂ (Set.range s)) :
    (Matrix.of fun a b => G a (β b)).det • w =
      ∑ a : Fin (c + 1), ((-1) ^ (a : ℕ) * (augmentedMinorMatrix3 (fun a' => G (a.succAbove a')) β w).det) • G a := by
  ext l
  have hz : (augmentedMinorMatrix3 G (Fin.cons l β) w).det = 0 := by
    have hB : augmentedMinorMatrix3 G (Fin.cons l β) w =
        Matrix.of fun a b => (vecCons w G a) ((Fin.cons l β : Fin (c + 2) → Fin P) b) := by
      refine Matrix.ext fun a b => ?_
      refine Fin.cases ?_ (fun a => ?_) a <;> simp [augmentedMinorMatrix3]
    rw [hB]
    refine det_eq_zero_of_rows_in_smaller_span _ s (fun a => ?_) _
    refine Fin.cases ?_ (fun a => ?_) a
    · simpa using hw
    · simpa using hG a
  rw [augmented_det_expand_first_column] at hz
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have : ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (augmentedMinorMatrix3 (fun a' => G (a.succAbove a')) β w).det =
      -∑ a : Fin (c + 1), (-1) ^ (a : ℕ) * (augmentedMinorMatrix3 (fun a' => G (a.succAbove a')) β w).det * G a l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this] at hz
  linear_combination hz

end ArithmeticCore.Hyperbolic2.Log2.AugmentedMinorCofactorIdentity
