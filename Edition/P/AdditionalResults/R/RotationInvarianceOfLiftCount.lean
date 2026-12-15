/- Reading edition
Verifies identities for the quarter rotation matrix and its inverse, over the integers and
modulo p, and concludes that the bounded lift count is invariant under right
multiplication by the rotation.
-/

module
public import P.AdditionalResults.S.SL2LiftCounting

@[expose] public section

namespace SL2LiftCounting

private lemma map_intCast_mul8 {p : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map (Int.cast : ℤ → ZMod p) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma map_cast_rotation {p : ℕ} :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod p) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma rotation_mul_cast_inverse_eq_one {p : ℕ} :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma rotation_mul_inverse_eq_one :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; -1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma inverse_mul_rotation_eq_one :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem count_mul_rotation_eq (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    boundedLiftCount2 p (g * !![0, -1; 1, 0]) T = boundedLiftCount2 p g T := by
  classical
  unfold boundedLiftCount2
  refine Finset.card_nbij' (fun M => Matrix.of.symm (Matrix.of M * !![0, 1; -1, 0]))
    (fun M => Matrix.of.symm (Matrix.of M * !![0, -1; 1, 0])) ?_ ?_ ?_ ?_
  · intro M hM
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hb, hDetAux4, hMapEq12⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb i 0, hb i 1, neg_le, le_neg]
    · simp [Matrix.det_mul, hDetAux4]
    · simp only [Equiv.apply_symm_apply, map_intCast_mul8, hMapEq12, mul_assoc, rotation_mul_cast_inverse_eq_one]
      exact mul_one g
  · intro M hM
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hb, hDetAux4, hMapEq12⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb i 0, hb i 1, neg_le, le_neg]
    · simp [Matrix.det_mul, hDetAux4]
    · simp only [Equiv.apply_symm_apply, map_intCast_mul8, hMapEq12, map_cast_rotation]
  · intro M _
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc, inverse_mul_rotation_eq_one, Matrix.mul_one,
      Equiv.symm_apply_apply]
  · intro M _
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc, rotation_mul_inverse_eq_one, Matrix.mul_one,
      Equiv.symm_apply_apply]

end SL2LiftCounting
