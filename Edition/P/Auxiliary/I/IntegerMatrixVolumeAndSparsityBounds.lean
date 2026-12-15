/- Reading edition
Combines entry size and row sparsity estimates to bound integer matrix volumes in terms of
image dimension and logarithmic costs of matrix sizes.
-/

module

public import P.Auxiliary.P.PrimeWeightedTauAndMatrixVolume

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace MatrixAndDegreeTheory
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem row_log_cost_from_rows (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) : logRowSupport (fromRows g g') =
    logRowSupport g + logRowSupport g' :=
  Fintype.sum_sum_type _

theorem rowLogCost_le_sizeLogCost {g : Matrix κ ι ℤ} {n : ℕ} (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    logRowSupport g ≤ Fintype.card κ * Real.log (1 + n) := by
  rw [logRowSupport, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  obtain ⟨s, hs, mem⟩ := h k
  have : (Finset.univ.filter fun i => g k i ≠ 0).card ≤ n :=
    (Finset.card_le_card fun i hi => mem i (Finset.mem_filter.1 hi).2).trans hs
  exact add_le_add_right (Nat.cast_le.2 this) 1

theorem mul_log_le_size_log_cost {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ sizeLogCost m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [sizeLogCost]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) (by positivity)

theorem mul_log_two_le_size_log_cost (m : ℕ) : m * Real.log 2 ≤ sizeLogCost m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [sizeLogCost]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_log_le_size_log_cost two_pos     (by linarith)

theorem log_entry_size_le_log_bound {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (matrixHeight g) ≤ Real.log q := by
  rcases (matrixHeight g).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h₀) (Nat.cast_le.2 (Finset.sup_le fun p _ => h p.1 p.2))

variable {A : ArithmeticModel} (d : DegreeTheory A) {S S' : A.M.Sub ι}

theorem volume_le_of_scalar_left_inverse [DecidableEq ι] (hS : A.Generated S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0)
    (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.volume3 S g ≤ FiniteRankModel.size2 S * Real.log q + logRowSupport g := by
  have inj : Function.Injective g.mulVec := fun x y h => by
    have := congrArg s.mulVec h
    simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hc this
  have hs' : ((c : ℚ)⁻¹ • intMatrixCast ℚ s) * intMatrixCast ℚ g = 1 := by
    rw [Matrix.smul_mul, ← intMatrixCast_mul, hs, intMatrixCast_smul, intMatrixCast_one, smul_smul,
        inv_mul_cancel₀ (Int.cast_ne_zero.2 hc),
      one_smul]
  have := d.commutant_bound_of_pow_sub g S hS inj
  have := mul_le_mul_of_nonneg_left (log_entry_size_le_log_bound hq) (FiniteRankModel.dim_nonneg S)
  rw [DegreeTheory.volume3, nsmul_eq_zero_of_mem_kernel, comap_bot_of_leftInverse hs', inf_bot_eq, deg_bot]
  linarith

theorem volume_block_map_le_card_log_two {X : A.M.Sub (ι ⊕ κ)} (hX : A.Generated X) :
    d.volume3 X (projLeft ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  have := d.cut X hX
  rw [DegreeTheory.volume3, kernel_fst_eq_bot_sum_flat, d.blockSum _ _ generated_bot (generated_comap _ hX), deg_bot]
  linarith

theorem volume_scaled_inclusion (hS : A.Generated S) {q : ℤ} (hq : q ≠ 0) :
    d.volume3 S (q • inclRight κ ι) = FiniteRankModel.size2 S * Real.log |(q : ℝ)| := by
  classical
  have split : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inclRight κ ι = 1 := by
    ext i j
    simp [mul_apply, inclRight, one_apply]
  rw [height_smul_origin_fixed d hS hq, volume_eq_add_of_split d split, image_inr_eq_bot_sum,
      d.blockSum _ _ generated_bot hS, deg_bot, FiniteRankModel.dim_sum, FiniteRankModel.dim_bot]
  ring

theorem volume_le_image_dim_log_add_cost (hS : A.Generated S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0) (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.volume3 S t ≤ FiniteRankModel.size2 (commutant_bound_of_pow_sub t S) * Real.log q + 2 * sizeLogCost
        (Fintype.card ι + Fintype.card κ) := by
  classical
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  let g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1)
  have proj : projLeft κ ι * g = t := by
    ext k i
    simp [g, mul_apply, projLeft]
  have left : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have norm : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · exact ht k i
    · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
      rw [one_apply]
      split_ifs <;> simp
  have hKernelLe : nsmul_eq_zero_of_mem_kernel t S ≤ comap2 (intMatrixCast ℚ g - intMatrixCast ℚ ((q :
      ℤ) • inclRight κ ι)) ⊥ := fun x hx => by
    rw [mem_comap2, mem_bot2, arithmeticAction_sub_apply, sub_eq_zero, intMatrixCast_fromRows, arithmeticAction_fromRows,
        mem_bot2.1 (mem_comap2.1 hx.2),
      intMatrixCast_smul, intMatrixCast_smul, arithmeticAction_smul_apply, arithmeticAction_smul_apply,
          intMatrixCast_one, arithmeticAction_one_apply, arithmeticAction_sndInclusion]
    ext (k | i) <;> simp
  have hmul := volume_mul_add_volume_kernel d hS (projLeft κ ι) g
  rw [proj, volume_eval_scale d hKernelLe, volume_scaled_inclusion d (generated_inf_ker t hS) hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have hExtensionRelation := volume_le_of_scalar_left_inverse d hS hq' left norm
  have hCut3 := volume_block_map_le_card_log_two d (generated_map (intMatrixCast ℚ g) hS)
  have hrows := rowLogCost_le_sizeLogCost (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := mul_log_le_size_log_cost (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := mul_log_two_le_size_log_cost (Fintype.card (κ ⊕ ι))
  rw [FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S, add_mul] at hExtensionRelation
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

theorem sup_left [DecidableEq ι] (hS : A.Generated S) (hS' : A.Generated S') :
    d.deg S + d.deg S' + A.tau2 (fromCols (1 : Matrix ι ι ℤ) 1) (blockSum2 S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  have hX := generated_direct_sum hS hS'
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have split : fromBlocks 1 (-1) 0 1 * g = 1 := by simp [g, fromBlocks_multiply]
  have proj : projLeft ι ι * g = fromCols 1 1 := by
    ext k (i | i) <;> simp [g, mul_apply, projLeft]
  have cast : intMatrixCast ℚ g = fromBlocks 1 1 0 1 := by
    ext (k | k) (i | i) <;> simp [g, one_apply]
  have hBlockSupEq : sharp_inequalities_and_all_degrees (commutant_bound_of_pow_sub g (blockSum2 S S')) = S ⊔ S' := by
    rw [sharp_inequalities_and_all_degrees, ← commutant_bound_of_pow_sub, ← int_image_mul, proj,
        commutant_bound_of_pow_sub, intMatrixCast_fromCols, intMatrixCast_one, map_blockSum_fromCols,
        SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2]
  have hBlockFlatEqInf : flat (commutant_bound_of_pow_sub g (blockSum2 S S')) = S ⊓ S' := ext2 fun y => by
    simp only [mem_comap2, mem_map2, mem_inf2, mem_prod2, arithmeticAction_sndInclusion, cast,
        arithmeticAction_fromBlocks, arithmeticAction_one_apply, arithmeticAction_zero_apply, zero_add]
    constructor
    · rintro ⟨x, ⟨h, h'⟩, e⟩
      have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
      exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
      ext (i | i) <;> simp
  have norm : ∀ k i, (g k i).natAbs ≤ 1 := by
    rintro (k | k) (i | i) <;> by_cases h : k = i <;> simp [g, h]
  have hrows : logRowSupport g ≤ Fintype.card ι * Real.log (1 + (2 : ℕ)) + Fintype.card ι * Real.log (1 + (1 : ℕ)) := by
    refine (row_log_cost_from_rows (fromCols 1 1) (fromCols 0 1)).trans_le (add_le_add (rowLogCost_le_sizeLogCost fun k => ?_)
      (rowLogCost_le_sizeLogCost fun k => ?_))
    · refine ⟨{.inl k, .inr k}, Finset.card_le_two, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
    · refine ⟨{.inr k}, (Finset.card_singleton _).le, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
  have hProjectionEstimate := tau_mul_add_tau_kernel d hX (projLeft ι ι) g
  rw [proj, tau_zero_of_left_inverse split, tau_zero_of_left_inverse split] at hProjectionEstimate
  have hExtensionRelation := volume_le_of_scalar_left_inverse d hX one_ne_zero (split.trans (one_smul _ _).symm) norm
  rw [volume_eq_add_of_split d split, d.blockSum _ _ hS hS', Nat.cast_one, Real.log_one] at hExtensionRelation
  have hCut3 := d.cut _ (generated_map (intMatrixCast ℚ g) hX)
  rw [hBlockSupEq, hBlockFlatEqInf, Fintype.card_sum] at hCut3
  have hLogThreeLeTwiceLogTwo : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hLogTwoUpper := Real.log_two_lt_d9
  have card : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Nat.cast_one, one_add_one_eq_two] at hrows
  push_cast at hCut3
  nlinarith

end MatrixAndDegreeTheory
end AuxiliaryTheory
