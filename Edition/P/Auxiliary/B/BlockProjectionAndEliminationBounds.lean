/- Reading edition
Splits dimension into projection and kernel contributions and combines local and global
bounds to assemble elimination estimates across two coordinate blocks.
-/

module

public import P.Auxiliary.M.MatrixActionsOnSubmoduleSystems

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SubmoduleMatrixLemmas
open ArithmeticModel
variable {A : ArithmeticModel} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem arithmeticAction_fstProjection (x : ι ⊕ κ → A.M.W) : act2 A.M.W (intMatrixCast ℚ (projLeft ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [arithmeticAction_apply, projLeft]

omit [Fintype ι] in
theorem arithmeticAction_sndInclusion (z : κ → A.M.W) : act2 A.M.W (intMatrixCast ℚ (inclRight ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  funext j
  cases j <;> simp [arithmeticAction_apply, inclRight]

theorem inr_transpose_mul_inr [DecidableEq κ] : (inclRight ι κ).transpose * inclRight ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, inclRight, Matrix.one_apply, eq_comm]

theorem reindex_eq_commutant (S : A.M.Sub (ι ⊕ κ)) : nsmul_eq_zero_of_mem_kernel (projLeft ι κ) S =
    commutant_bound_of_pow_sub (inclRight ι κ) (flat S) := by
  refine sub_ext fun x => ?_
  simp only [mem_inf2, mem_comap2, mem_bot2, mem_map2, arithmeticAction_fstProjection, arithmeticAction_sndInclusion]
  constructor
  · rintro ⟨hx, h0⟩
    have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      funext j
      cases j with
      | inl i => exact (congrFun h0 i).symm
      | inr k => rfl
    exact ⟨fun k => x (.inr k), e.symm ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩

theorem map_inr_injective {T T' : A.M.Sub κ} (h : commutant_bound_of_pow_sub (inclRight ι κ) T =
    commutant_bound_of_pow_sub (inclRight ι κ) T') : T = T' := by
  classical
  have := congrArg (commutant_bound_of_pow_sub (inclRight ι κ).transpose) h
  rwa [intMap_intMap, intMap_intMap, inr_transpose_mul_inr, commutant_bound_of_pow_sub, commutant_bound_of_pow_sub,
      castMatrix_one, map_one2, map_one2] at this

theorem dim_eq_projection_add_flat (S : A.M.Sub (ι ⊕ κ)) : FiniteRankModel.size2 S =
    FiniteRankModel.size2 (sharp_inequalities_and_all_degrees S) + FiniteRankModel.size2 (flat S) := by
  classical
  have hs : intMatrixCast ℚ (inclRight ι κ).transpose * intMatrixCast ℚ (inclRight ι κ) = 1 := by
    rw [← castMatrix_mul, inr_transpose_mul_inr, castMatrix_one]
  rw [FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (projLeft ι κ)) S, ← dim_map_eq_of_left_inv hs (flat S)]
  exact congrArg (_ + FiniteRankModel.size2 ·) (reindex_eq_commutant S)

theorem kernel_map_eq_map_kernel_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    nsmul_eq_zero_of_mem_kernel s (commutant_bound_of_pow_sub t S) = commutant_bound_of_pow_sub t
        (nsmul_eq_zero_of_mem_kernel (s * t) S) := by
  refine sub_ext fun z => ?_
  simp only [mem_inf2, mem_comap2, mem_bot2, mem_map2, castMatrix_mul, arithmeticAction_mul_apply]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, h0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h0⟩

section BlockMatrices
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : projLeft ι κ' * p = projLeft ι κ) (h₂ : p * inclRight ι κ = inclRight ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem projection_map_eq : sharp_inequalities_and_all_degrees (commutant_bound_of_pow_sub p S) =
    sharp_inequalities_and_all_degrees S := by
  rw [sharp_inequalities_and_all_degrees, ← commutant_bound_of_pow_sub, intMap_intMap, h₁]

include h₂

theorem flat_map_eq_map_flat : flat (commutant_bound_of_pow_sub p S) = commutant_bound_of_pow_sub q (flat S) := by
  apply map_inr_injective (ι := ι)
  rw [← reindex_eq_commutant, kernel_map_eq_map_kernel_mul, h₁, reindex_eq_commutant, intMap_intMap, intMap_intMap, h₂]

theorem dim_drop_eq_flat_dim_drop :
    FiniteRankModel.size2 S - FiniteRankModel.size2 (commutant_bound_of_pow_sub p S) =
        FiniteRankModel.size2 (flat S) - FiniteRankModel.size2 (commutant_bound_of_pow_sub q (flat S)) := by
  rw [dim_eq_projection_add_flat S, dim_eq_projection_add_flat (commutant_bound_of_pow_sub p S), projection_map_eq h₁,
      flat_map_eq_map_flat h₁ h₂]
  ring

theorem local_defect_block_le (ℓ : Nat.Primes) :
    A.localMapDefect ℓ (projLeft ι κ) S + A.localMapDefect ℓ q (flat S) ≤ A.localMapDefect ℓ (projLeft ι κ')
        (commutant_bound_of_pow_sub p S) + A.localMapDefect ℓ p S := by
  classical
  rw [← extendedLocalDefect_mul_add_rel, h₁, reindex_eq_commutant, reindex_eq_commutant, flat_map_eq_map_flat h₁ h₂,
      lift_map_of_left_inverse ℓ inr_transpose_mul_inr,
    lift_map_of_left_inverse ℓ inr_transpose_mul_inr, map_map2, h₂, ← map_map2]
  exact add_le_add_right (rel_le_rel_map_of_left_inv _ inr_transpose_mul_inr _ _) _

theorem global_defect_block_le :
    A.globalMapDefect (projLeft ι κ) S + A.globalMapDefect q (flat S) ≤ A.globalMapDefect (projLeft ι κ')
        (commutant_bound_of_pow_sub p S) + A.globalMapDefect p S :=
  tsum_log_weighted_add_le (local_defect_block_le h₁ h₂ S)

end BlockMatrices

def optionSumEquiv2 (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem projection_mul_block_elimination (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    projLeft ι κ' * eliminationMatrix (optionSumEquiv2 ι e) (Sum.elim 0 v) = projLeft ι κ := by
  classical
  ext i j
  rcases j with i' | k
  · simp [Matrix.mul_apply, projLeft, eliminationMatrix, optionSumEquiv2, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, projLeft, eliminationMatrix, optionSumEquiv2]

theorem block_elimination_mul_inr (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    eliminationMatrix (optionSumEquiv2 ι e) (Sum.elim 0 v) * inclRight ι κ = inclRight ι κ' * eliminationMatrix e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | k' <;> cases o <;> simp [Matrix.mul_apply, inclRight, eliminationMatrix, optionSumEquiv2]

theorem of_flat_and_projection {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.Elimination2 κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S) (h : A.Elimination2 ι
        (sharp_inequalities_and_all_degrees S) a c X y) :
    ∃ X'', X' + A.globalMapDefect (projLeft ι κ) S + X ≤ X'' ∧
      A.Elimination2 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  classical
  induction h' with
  | nil κ T a' c' =>
    have ht : projLeft ι κ = equivMatrix ℤ (Equiv.sumEmpty ι κ).symm.symm := by
      ext i j
      rcases j with i' | k
      · by_cases hi : i' = i <;> simp [projLeft, equivMatrix, hi]
      · exact isEmptyElim k
    obtain ⟨h0, hEstimate38⟩ := defect_zero_of_reindex (Equiv.sumEmpty ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert hEstimate38 using 1
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · exact add_zero y
  | @step κ κ' _ _ e v T a' c' X' y' hWitness _ ih =>
    subst hT
    have h₁ := projection_mul_block_elimination (ι := ι) e v
    have h₂ := block_elimination_mul_inr (ι := ι) e v
    obtain ⟨X₁, hX, hEstimate38⟩ := ih (commutant_bound_of_pow_sub (eliminationMatrix (optionSumEquiv2 ι e)
        (Sum.elim 0 v)) S) (flat_map_eq_map_flat h₁ h₂ S).symm
      (by rwa [projection_map_eq h₁])
    have hStep := Elimination2.step (optionSumEquiv2 ι e) (Sum.elim 0 v) S (Sum.elim a a') (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · exact hWitness k hj)
      (by convert hEstimate38 using 1 <;> funext j <;> cases j <;> rfl)
    refine ⟨A.globalMapDefect (eliminationMatrix (optionSumEquiv2 ι e) (Sum.elim 0 v)) S + X₁, ?_, ?_⟩
    · calc A.globalMapDefect (eliminationMatrix e v) (flat S) + X' + A.globalMapDefect (projLeft ι κ) S + X
          = A.globalMapDefect (projLeft ι κ) S + A.globalMapDefect (eliminationMatrix e v) (flat S) + (X' + X) := by ring
        _ ≤ _ := add_le_add_left (global_defect_block_le h₁ h₂ S) _
        _ = A.globalMapDefect (eliminationMatrix (optionSumEquiv2 ι e) (Sum.elim 0 v)) S +
            (X' + A.globalMapDefect (projLeft ι κ') (commutant_bound_of_pow_sub (eliminationMatrix (optionSumEquiv2 ι e)
                (Sum.elim 0 v)) S) + X) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [dim_drop_eq_flat_dim_drop h₁ h₂] at hStep
      convert hStep using 1
      simp only [optionSumEquiv2, Equiv.coe_fn_mk, Option.elim_none, Sum.elim_inr]
      ring

end SubmoduleMatrixLemmas
end AuxiliaryTheory
