/- Reading edition
Shows exponential sums are closed under finite sums, matrix product entries, powers of
diagonalizable units and list products, so entries of interleaved matrix power products
are exponential sums.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

variable {K : Type} [Field K] {N k : ℕ}

private lemma exp_sum_finset_sum (h : ExponentialSumClosureLaws) {ι : Type} (s : Finset ι)
    (f : ι → (Fin k → ℤ) → K) (hf : ∀ t ∈ s, IsExponentialSum (f t)) :
    IsExponentialSum fun n => ∑ t ∈ s, f t n := by
  have hs := Finset.sum_induction f (fun g => IsExponentialSum g)
    (fun a b ha hb => (h K k).2.2.1 a b ha hb) ((h K k).1 0) hf
  convert hs using 1
  funext n
  simp [Finset.sum_apply]

private lemma exp_sum_matrix_mul_entry (h : ExponentialSumClosureLaws)
    {M M' : (Fin k → ℤ) → Matrix (Fin N) (Fin N) K}
    (hM : ∀ a b, IsExponentialSum fun n => M n a b)
    (hM' : ∀ a b, IsExponentialSum fun n => M' n a b) (a b : Fin N) :
    IsExponentialSum fun n => (M n * M' n) a b := by
  simp only [Matrix.mul_apply]
  exact exp_sum_finset_sum h _ (fun t n => M n a t * M' n t b)
    fun t _ => (h K k).2.2.2 _ _ (hM a t) (hM' t b)

private lemma exp_sum_diag_unit_pow_entry (h : ExponentialSumClosureLaws)
    (A : (Matrix (Fin N) (Fin N) K)ˣ) (hA : IsDiagonalizableOverField (A : Matrix (Fin N) (Fin N) K))
    (i : Fin k) (a b : Fin N) :
    IsExponentialSum fun n : Fin k → ℤ =>
      ((A ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) a b := by
  obtain ⟨P, μ, hMuSpec12⟩ := hA
  have hμ : ∀ t, μ t ≠ 0 := by
    intro t ht
    have hDetAux4 := Matrix.isUnits_det_units A
    rw [hMuSpec12, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ t) ht] at hDetAux4
    simp at hDetAux4
  obtain ⟨u, hu⟩ : ∃ u : Fin N → Kˣ, ∀ t, (u t : K) = μ t :=
    ⟨fun t => Units.mk0 _ (hμ t), fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin N → Kˣ) →* (Matrix (Fin N) (Fin N) K)ˣ,
      ∀ v, (φ v : Matrix (Fin N) (Fin N) K) = Matrix.diagonal fun t => (v t : K) :=
    ⟨(Units.map (Matrix.diagonalRingHom (Fin N) K : (Fin N → K) →* Matrix (Fin N) (Fin N) K)).comp
      MulEquiv.piUnits.symm.toMonoidHom, fun _ => rfl⟩
  have hA' : A = P * φ u * P⁻¹ := by
    ext : 1
    rw [Units.val_mul, Units.val_mul, hφ, hMuSpec12]
    congr 2
    exact Matrix.diagonal_eq_diagonal_iff.mpr fun t => (hu t).symm
  have key : ∀ n : Fin k → ℤ, ((A ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K)
      = (P : Matrix (Fin N) (Fin N) K) * Matrix.diagonal (fun t => ((u t ^ n i : Kˣ) : K)) *
        ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) := by
    intro n
    rw [hA', conj_zpow, ← map_zpow, Units.val_mul, Units.val_mul, hφ]
    rfl
  simp only [key]
  have hdiag : ∀ a b, IsExponentialSum fun n : Fin k → ℤ =>
      (Matrix.diagonal (fun t => ((u t ^ n i : Kˣ) : K))) a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      exact (h K k).2.1 i (u a)
    · simp only [Matrix.diagonal_apply_ne _ hab]
      exact (h K k).1 0
  exact exp_sum_matrix_mul_entry h
    (M := fun _ => (P : Matrix (Fin N) (Fin N) K) * _)
    (M' := fun _ => ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K))
    (exp_sum_matrix_mul_entry h (M := fun _ => (P : Matrix (Fin N) (Fin N) K))
      (fun a b => (h K k).1 _) hdiag) (fun a b => (h K k).1 _) a b

private lemma exp_sum_list_prod_entry (h : ExponentialSumClosureLaws) :
    ∀ (j : ℕ) (F : Fin j → (Fin k → ℤ) → Matrix (Fin N) (Fin N) K),
      (∀ l a b, IsExponentialSum fun n => F l n a b) →
        ∀ a b, IsExponentialSum fun n => (List.ofFn fun l => F l n).prod a b
  | 0, F, _, a, b => by
    simpa using (h K k).1 ((1 : Matrix (Fin N) (Fin N) K) a b)
  | j + 1, F, hF, a, b => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact exp_sum_matrix_mul_entry h (hF 0)
      (exp_sum_list_prod_entry h j _ fun l => hF l.succ) a b

theorem interleaved_matrix_product_exp_sum : MatrixExpansionOfClosureLaws := by
  unfold MatrixExpansionOfClosureLaws MatrixPolynomialExponentialExpansion
  intro h K _ N k B A hA G
  have hW : ∀ a b, IsExponentialSum fun n => interleavedMatrixPowerProduct B A n a b := by
    intro a b
    unfold interleavedMatrixPowerProduct
    exact exp_sum_matrix_mul_entry h (fun a b => (h K k).1 (B 0 a b))
      (exp_sum_list_prod_entry h k
        (fun l n => ((A l ^ n l : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) *
          B l.succ)
        fun l => exp_sum_matrix_mul_entry h (exp_sum_diag_unit_pow_entry h (A l) (hA l) l)
          fun a b => (h K k).1 (B l.succ a b)) a b
  induction G using MvPolynomial.induction_on with
  | C c => simpa using (h K k).1 c
  | add p q hp hq =>
    convert (h K k).2.2.1 _ _ hp hq using 1
    funext n
    simp
  | mul_X p x hp =>
    convert (h K k).2.2.2 _ _ hp (hW x.1 x.2) using 1
    funext n
    simp

end ArithmeticCore.Roth2.Subspace2
