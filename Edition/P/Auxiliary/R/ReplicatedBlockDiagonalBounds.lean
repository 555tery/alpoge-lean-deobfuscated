/- Reading edition
Analyzes block-diagonal repetition of integer matrices and replicated subobjects, showing
injectivity, entry bounds, additivity of local defects and support logarithms, and
transfers bound predicates through replication and reindexing.
-/

module

public import P.Auxiliary.S.SubmoduleReindexingAndMass
public import P.Auxiliary.C.ConeBoundsAndFiniteWitnesses

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
namespace MassReindexing
variable {A : ArithmeticModel} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev blockDiagRepeat (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ := Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem arithmeticAction_blockDiagRepeat (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    act2 A.M.W (intMatrixCast ℚ (blockDiagRepeat n t)) x (k, j) = act2 A.M.W (intMatrixCast ℚ t) (fun i => x (i, j)) k := by
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Int.cast (R := ℚ))]

theorem map_blockDiagRepeat_replicate (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : commutant_bound_of_pow_sub
    (blockDiagRepeat n t) (replicate2 n S) = replicate2 n (commutant_bound_of_pow_sub t S) :=
  sub_ext fun x => by
    simp only [mem_map2, mem_pi2]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨_, hy j, funext fun k => (arithmeticAction_blockDiagRepeat n t y k j).symm⟩
    · intro h
      choose y hy hx using h
      refine ⟨fun p => y p.2 p.1, hy, funext fun ⟨k, j⟩ => ?_⟩
      rw [arithmeticAction_blockDiagRepeat]
      exact congrFun (hx j) k

omit [Fintype κ] in
theorem injective_blockDiagRepeat_mulVec (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (blockDiagRepeat n t).mulVec := by
  intro x y h
  ext ⟨i, j⟩
  refine congrFun (ht (a₁ := fun i => x (i, j)) (a₂ := fun i => y (i, j)) (funext fun k => ?_)) i
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun h (k, j)

omit [Fintype ι] [Fintype κ] in
theorem log_abs_blockDiagRepeat_le (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ} (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q)
    (h : blockDiagRepeat n t p q ≠ 0) : Real.log |(blockDiagRepeat n t p q : ℝ)| ≤ r := by
  simp only [Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢
  · exact ht _ _ h
  · exact absurd rfl h

theorem rowSupportLog_blockDiagRepeat (n : ℕ) (t : Matrix κ ι ℤ) : logRowSupport (blockDiagRepeat n t) = n * logRowSupport t := by
  classical
  have h (k : κ) (j : Fin n) : (Finset.univ.filter fun p => blockDiagRepeat n t (k, j) p ≠ 0).card =
      (Finset.univ.filter fun i => t k i ≠ 0).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · simp [Matrix.blockDiagonal_apply]
    · simp
    · rintro ⟨i, j'⟩
      simp +contextual [Matrix.blockDiagonal_apply]
  unfold logRowSupport
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [Finset.filter_congr_decidable, h k j]]
  simp

theorem localDefect_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') {t : Matrix κ ι ℤ}
    {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.globalMapDefect t' (perm_matrix e S) = A.globalMapDefect t S := by
  have : t' = t.submatrix f.symm e.symm := by
    ext k i
    simp [← h]
  simp only [this, globalMapDefect, extendedLocalDefect_reindex]

theorem localDefect_fromBlocks (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.globalMapDefect (Matrix.fromBlocks t 0 0 t') (blockSum2 S S') = A.globalMapDefect t S + A.globalMapDefect t' S' := by
  simp only [globalMapDefect, extendedLocalDefect_blockDiagonal, mul_add, ENNReal.tsum_add]

theorem localDefect_blockDiagRepeat (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalMapDefect (blockDiagRepeat n t) (replicate2 n S) = n * A.globalMapDefect t S := by
  induction n with
  | zero =>
    have h (ℓ : Nat.Primes) : A.localMapDefect ℓ (blockDiagRepeat 0 t) (replicate2 0 S) = 0 :=
      extendedLocalDefect_of_left_inverse ℓ (s := 0) (Subsingleton.elim _ _) _
    simp [globalMapDefect, h]
  | succ n ih =>
    have h := localDefect_reindex (sumProdFinSuccEquiv ι n) (sumProdFinSuccEquiv κ n) (t := Matrix.fromBlocks t 0 0 (blockDiagRepeat n t))
      (t' := blockDiagRepeat (n + 1) t) ?_ (blockSum2 S (replicate2 n S))
    · rw [reindex_blockSum_stack_succ fun _ => S, localDefect_fromBlocks, ih] at h
      rw [h]
      push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [sumProdFinSuccEquiv, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem generated_replicate (n : ℕ) {S : A.M.Sub ι} (h : A.Generated S) : A.Generated (replicate2 n S) :=
    generated_finite_product fun _ => h

theorem EquivariantBasisChanges.has_bound {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : EquivariantBasisChanges S S')
    {α s : ℝ} (hs : A.HasConeLowerBound S α s) :
    A.HasConeLowerBound S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.perm_matrix e

theorem hasBound_replicate_of_map {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (hS : A.Generated S) {r : ℝ}
    (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.HasConeLowerBound (replicate2 n (commutant_bound_of_pow_sub g S)) (α - r) s) :
    A.HasConeLowerBound (replicate2 n S) α (s + n * A.tau2 g S - n * logRowSupport g) := by
  rw [← map_blockDiagRepeat_replicate] at h
  have := HasConeLowerBound.binomialRowFactor (α := α) (injective_blockDiagRepeat_mulVec n hg) (fun p q hpq =>
      (log_abs_blockDiagRepeat_le n hr p q hpq).trans (by simp)) h
  rwa [localDefect_blockDiagRepeat, rowSupportLog_blockDiagRepeat, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ← tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated g hS)] at this

def replicateSum (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  perm_matrix (Equiv.sumProdDistrib ι κ (Fin n)) (replicate2 n S)

theorem equivBasis_replicate_replicateSum (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : EquivariantBasisChanges (replicate2 n S)
    (replicateSum n S) := ⟨_, rfl⟩

theorem generated_replicateSum (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.Generated S) : A.Generated (replicateSum n S) :=
  generated_map _ (generated_replicate n h)

theorem mem_replicateSum_iff (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W) (z : κ × Fin n → A.M.W) :
    Sum.elim x z ∈ (replicateSum n S).1 ↔ ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  rw [replicateSum, mem_reindex, mem_pi2]
  refine forall_congr' fun j => iff_of_eq ?_
  congr 1
  ext (i | k) <;> rfl

theorem flat_replicateSum (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (replicateSum n S) = replicate2 n (flat S) :=
  sub_ext fun x => by simp only [mem_flat, mem_replicateSum_iff, mem_pi2]

theorem projection_replicateSum (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : sharp_inequalities_and_all_degrees (replicateSum n S) =
    replicate2 n (sharp_inequalities_and_all_degrees S) :=
  sub_ext fun x => by
    simp only [mem_fstProjection, mem_replicateSum_iff, mem_pi2]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨_, hz j⟩
    · intro h
      choose z hz using h
      exact ⟨fun p => z p.2 p.1, hz⟩

theorem tau_projection_replicateSum (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.Generated S) :
    A.tau2 (projLeft _ _) (replicateSum n S) = n * A.tau2 (projLeft ι κ) S := by
  rw [tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ (generated_replicateSum n h)),
      tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ h), replicateSum,
    localDefect_reindex _ (.refl _) (t := blockDiagRepeat n (projLeft ι κ)), localDefect_blockDiagRepeat,
        ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rintro ⟨k, j⟩ ⟨i | i, j'⟩
  · by_cases hj : j' = j <;> by_cases hi : i = k <;> simp [projLeft, Matrix.blockDiagonal_apply, hi, hj, Ne.symm]
  · simp [projLeft, Matrix.blockDiagonal_apply]

end MassReindexing
end ArithmeticModel
end AuxiliaryTheory
