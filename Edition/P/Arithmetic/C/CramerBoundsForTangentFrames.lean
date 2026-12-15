/- Reading edition
Uses column replacement, Cramer's rule and an inverse minor identity to normalize tangent
vectors while controlling the change of basis determinant.
-/

module
public import P.Arithmetic.L.LocalTangentDeterminantEstimates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open Function Matrix

namespace BoundedTangentNormalization

variable {F : Type} [Field F] {κ : Type} {n : ℕ}

def augmentedMatrix4 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → κ → F) j (I i)

theorem det_augmentedMatrix (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) :
    (augmentedMatrix4 z y I).det = augmentedMinor z y I :=
  rfl

omit [Field F] in
theorem augmentedMatrix_updateCol [CommRing F] [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (i : Fin (n + 1)) (l : κ) :
    (augmentedMatrix4 z y I).updateCol i (fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) =
      augmentedMatrix4 z y (update I i l) := by
  ext j i'
  rw [Matrix.updateCol_apply]
  by_cases h : i' = i
  · subst h
    simp [augmentedMatrix4]
  · simp [augmentedMatrix4, h]

theorem inv_mulVec_eq_minor_ratio [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ)
    (l : κ) (i : Fin (n + 1)) :
    ((augmentedMatrix4 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) i =
      augmentedMinor z y (update I i l) / augmentedMinor z y I := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
    Matrix.cramer_apply, augmentedMatrix_updateCol, det_augmentedMatrix, det_augmentedMatrix, Ring.inverse_eq_inv',
    smul_eq_mul, div_eq_inv_mul]

theorem augmentedMinor_comp_perm (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (σ : Equiv.Perm (Fin (n + 1))) :
    augmentedMinor z y (I ∘ σ) = Equiv.Perm.sign σ * augmentedMinor z y I :=
  Matrix.det_permute' σ (augmentedMatrix4 z y I)

theorem exists_nonzero_minor_starting_at [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (b : κ) (hp : augmentedMinor z y ≠ 0)
    (hb : z b ≠ 0) : ∃ I : Fin (n + 1) → κ, I 0 = b ∧ augmentedMinor z y I ≠ 0 := by
  obtain ⟨I, hI⟩ := Function.ne_iff.mp hp
  replace hI : augmentedMinor z y I ≠ 0 := hI
  set M := augmentedMatrix4 z y I
  set u := M⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b
  have hDetAux4 : IsUnit M.det := (isUnit_iff_ne_zero).mpr hI
  have hu : u ≠ 0 := by
    intro h0
    have hMAux3 : M *ᵥ u = fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hDetAux4, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at hMAux3
    exact hb (by simpa using (congrFun hMAux3 0).symm)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hj' : augmentedMinor z y (update I j b) ≠ 0 := by
    intro h0
    apply hj
    simp only [u, M, inv_mulVec_eq_minor_ratio z y I, h0, zero_div, Pi.zero_apply]
  refine ⟨update I j b ∘ Equiv.swap 0 j, by simp, ?_⟩
  rw [augmentedMinor_comp_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 j)) with h | h <;> simp [h, hj']

theorem det_inv_tail_mul_det (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hM : M.det ≠ 0) :
    (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det * M.det = M 0 0 := by
  set A := M⁻¹.updateRow 0 (Pi.single 0 1)
  have hMAux8 : A * M = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0) := by
    ext j i
    cases j using Fin.cases with
    | zero => simp [A, Matrix.mul_apply, Pi.single_apply]
    | succ j =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero j), Matrix.mul_apply]
      simp only [A, Matrix.updateRow_ne (Fin.succ_ne_zero j)]
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul M ((isUnit_iff_ne_zero).mpr hM)]
  have hA : A.det = (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [A, Fin.succ_ne_zero, Matrix.submatrix]
  have hB : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0)).det = M 0 0 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h1 : (Matrix.of fun i j : Fin n => if i = j then (1 : F) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    simp [Matrix.one_apply, Fin.succ_ne_zero, Matrix.submatrix, h1]
  rw [← hA, ← Matrix.det_mul, hMAux8, hB]

end BoundedTangentNormalization

open BoundedTangentNormalization

theorem exists_bounded_tangent_normalization : BoundedTangentNormalization := by
  intro F _ v r n z y b hp hb
  obtain ⟨I₁, hInitialValue, hI₁⟩ := exists_nonzero_minor_starting_at z y b hp hb
  have : Nonempty {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} := ⟨⟨I₁, hInitialValue⟩⟩
  obtain ⟨⟨I, hINeBot⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} => v (augmentedMinor z y J)
  have hpos : 0 < v (augmentedMinor z y I) :=
    (v.pos hI₁).trans_le (hmax ⟨I₁, hInitialValue⟩)
  have hI : augmentedMinor z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (augmentedMatrix4 z y I)⁻¹ j.succ k.succ, fun j => (augmentedMatrix4 z y I)⁻¹ j.succ 0, fun j l => ?_, ?_⟩
  · have hAction4 : ∑ k, (Matrix.of fun j k : Fin n => (augmentedMatrix4 z y I)⁻¹ j.succ k.succ) j k * y k l +
        (augmentedMatrix4 z y I)⁻¹ j.succ 0 * z l =
        ((augmentedMatrix4 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → F) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [hAction4, inv_mulVec_eq_minor_ratio z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, hINeBot]⟩
  · have hDetAux4 := det_inv_tail_mul_det (augmentedMatrix4 z y I) (by rwa [det_augmentedMatrix])
    have hNonvanishing : augmentedMatrix4 z y I 0 0 = z b := by simp [augmentedMatrix4, hINeBot]
    rw [det_augmentedMatrix, hNonvanishing] at hDetAux4
    rw [← hDetAux4, map_mul]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range fun J => v (augmentedMinor z y J)).bddAbove I) (v.nonneg _)

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
