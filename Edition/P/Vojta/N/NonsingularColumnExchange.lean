/- Reading edition
Constructs a permutation of one invertible matrix’s columns so that replacing successive
initial columns of another invertible matrix preserves a nonzero determinant.
-/

module
public import P.Vojta.D.DifferentialModelAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Derivations2

open Matrix

def mixedColumnMatrix {K : Type} {s : ℕ} (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s)) (k : ℕ) :
    Matrix (Fin s) (Fin s) K :=
  Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

theorem exists_update_col_det_ne_zero {K : Type} [Field K] {s : ℕ} (A M : Matrix (Fin s) (Fin s) K)
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) : ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra hNonzero
  have h : ∀ j, (A.updateCol k fun a => M a j).det = 0 := fun j => by
    by_contra hj
    exact hNonzero ⟨j, hj⟩
  have hAction4 : ∀ j, (A.adjugate * M) k j = 0 := by
    intro j
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hZeroTerm := det_eq_zero_of_row_eq_zero k hAction4
  rw [det_mul, det_adjugate] at hZeroTerm
  exact mul_ne_zero (pow_ne_zero _ hA) hM hZeroTerm

theorem det_update_col_eq_zero_of_duplicate {K : Type} [CommRing K] {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (k i : Fin s)
    (hik : i ≠ k) (v : Fin s → K) (hWitness : ∀ a, A a i = v a) : (A.updateCol k v).det = 0 :=
  det_zero_of_column_eq hik fun a => by rw [updateCol_ne hik, updateCol_self, hWitness]

theorem exists_perm_nonsingular_column_prefixes {K : Type} [Field K] {s : ℕ} (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (mixedColumnMatrix M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    have hN' : mixedColumnMatrix M N 1 0 = N := by
      ext a i
      simp [mixedColumnMatrix]
    rw [hN']
    exact hN
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (Nat.le_of_succ_le hk)
    let levelStepCount : Fin s := ⟨k, Nat.lt_of_succ_le hk⟩
    have hKLe : (levelStepCount : ℕ) = k := rfl
    obtain ⟨j, hj⟩ := exists_update_col_det_ne_zero (mixedColumnMatrix M N π k) M (hπ k le_rfl) hM levelStepCount
    obtain ⟨m, hm⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have hAuxBound6 : k ≤ (m : ℕ) := by
      by_contra hle
      have hlt : (m : ℕ) < k := by omega
      apply hj
      refine det_update_col_eq_zero_of_duplicate _ levelStepCount m (fun h => ?_) _ fun a => ?_
      · have := congrArg Fin.val h
        omega
      · simp [mixedColumnMatrix, hlt, hm]
    have hAgreement : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap levelStepCount m) i = π i := by
      intro i hi
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro h
        have := congrArg Fin.val h
        omega
      · intro h
        have := congrArg Fin.val h
        omega
    refine ⟨π * Equiv.swap levelStepCount m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · have heq : mixedColumnMatrix M N (π * Equiv.swap levelStepCount m) k' = mixedColumnMatrix M N π k' := by
        ext a i
        simp only [mixedColumnMatrix, of_apply]
        split_ifs with h
        · rw [hAgreement i (by omega)]
        · rfl
      rw [heq]
      exact hπ k' (by omega)
    · have heq : mixedColumnMatrix M N (π * Equiv.swap levelStepCount m) (k + 1) =
          (mixedColumnMatrix M N π k).updateCol levelStepCount fun a => M a j := by
        ext a i
        by_cases hi : i = levelStepCount
        · subst hi
          simp [mixedColumnMatrix, hKLe, hm]
        · rw [updateCol_ne hi]
          simp only [mixedColumnMatrix, of_apply]
          have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
          by_cases hlt : (i : ℕ) < k
          · simp [hlt, show (i : ℕ) < k + 1 by omega, hAgreement i hlt]
          · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]
      rw [heq]
      exact hj

theorem nonsingular_column_exchange : NonsingularColumnExchange := by
  intro K _ s M N hM hN
  obtain ⟨π, hπ⟩ := exists_perm_nonsingular_column_prefixes M N hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  change (mixedColumnMatrix M N π k).det ≠ 0
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · have heq : mixedColumnMatrix M N π k = mixedColumnMatrix M N π s := by
      ext a i
      simp [mixedColumnMatrix, lt_trans i.isLt hk]
    rw [heq]
    exact hπ s le_rfl

end ArithmeticCore.V.Derivations2
