/- Reading edition
Bounds how a degree function on block-sum subobjects changes under shear matrices and
column scalings, giving exact formulas for diagonal scalings and inequalities with
logarithmic and dimension-dependent error terms.
-/

module

public import P.Auxiliary.R.RationalVolumeBlockEstimates

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace DegreeEstimates2
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev shearMatrix {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev diagonal2 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

theorem map_shear_blockSum_inf_comap [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubmoduleModel.Sub.comap2 (t' - t * g) ⊥) :
    (blockSum2 (S ⊓ SubmoduleModel.Sub.comap2 t ⊥) S').map (shearMatrix (-g)) = blockSum2 S S' ⊓
        SubmoduleModel.Sub.comap2 (fromCols t t') ⊥ := by
  have e : ∀ b ∈ S'.1, act2 A.M.W t' b = act2 A.M.W t (act2 A.M.W g b) := fun b hb => by
    have := mem_bot2.1 (mem_comap2.1 (h₂ hb))
    rwa [arithmeticAction_sub_apply, arithmeticAction_mul_apply, sub_eq_zero] at this
  refine ext2 fun y => ?_
  simp only [mem_map2, mem_inf2, mem_comap2, mem_prod2, mem_bot2, arithmeticAction_fromBlocks, arithmeticAction_fromCols,
      arithmeticAction_one_apply, arithmeticAction_zero_apply,
    arithmeticAction_neg_apply, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨ha, hK⟩, hb⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨S.1.add_mem ha (S.1.neg_mem (h₁ ⟨_, hb, rfl⟩)), hb⟩, ?_⟩
    change act2 A.M.W t (_ + -_) + _ = 0
    rw [map_add, map_neg, hK, e _ hb, zero_add, neg_add_cancel]
  · rintro ⟨⟨ha, hb⟩, hK⟩
    refine ⟨Sum.elim ((fun i => y (.inl i)) + act2 A.M.W g fun k => y (.inr k)) fun k => y (.inr k),
      ⟨⟨S.1.add_mem ha (h₁ ⟨_, hb, rfl⟩), ?_⟩, hb⟩, ?_⟩
    · change act2 A.M.W t (_ + _) = 0
      rw [map_add, ← e _ hb, hK]
    · ext (i | k) <;> simp

theorem degree_le_of_unit_shear (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (hg : entriesBoundedBy g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubmoduleModel.Sub.comap2 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalVolume S' t' ≤ d.rationalVolume S t + 2 * sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := generated_direct_sum (generated_inf_kernel hS t) hS'
  have plus := d.rationalVolume_fromCols_of_map_le hS hS' t t' h₃.le
  have hDirectSumEstimate := rationalVolume_fromCols_of_map_le2 d hS hS' t t' h₃.ge
  have cut := height_fst_le d (generated_inf_kernel (generated_direct_sum hS hS') (fromCols t t'))
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * shearMatrix (-g) = fromCols 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have mul := rationalVolume_mul_of_fixed_kernel d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := shearMatrix (-g)) fun x hx => by
    have h₀ := mem_bot2.1 (mem_comap2.1 hx.2)
    rw [snd, arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_one_apply, zero_add] at h₀
    rw [mem_comap2, mem_bot2, arithmeticAction_sub_apply, arithmeticAction_one_apply, arithmeticAction_fromBlocks, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have commutant_bound_of_pow_sub := rationalVolume_le_sizeLogCost d hK (g := shearMatrix (-g)) (s := shearMatrix g)
    (by simp [fromBlocks_multiply])
    (entriesBoundedBy_fromBlocks entriesBoundedBy_one (fun k i => by simpa using hg k i) entriesBoundedBy_zero entriesBoundedBy_one)
  rw [snd, rationalVolume_directSum_snd d (generated_inf_kernel hS t) hS', map_shear_blockSum_inf_comap h₁ h₂] at mul
  rw [Fintype.card_sum] at commutant_bound_of_pow_sub
  linarith

theorem degree_le_of_bounded_shear (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix κ ι ℚ} {t' :
    Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : entriesBoundedBy g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubmoduleModel.Sub.comap2 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalVolume S' t' ≤ d.rationalVolume S t + FiniteRankModel.size2 (M := A.M) (S.map t) * Real.log N +
      3 * sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx, hXBound, hgx⟩ := exists_rat_entry_bound hN hg
  have hx' : (0 : ℝ) < x := Rat.cast_pos.2 hx
  have := degree_le_of_unit_shear d hS hS' (t := x • t) (t' := t') (g := x⁻¹ • g)
    (entriesBoundedBy_mono (entriesBoundedBy_smul hgx x⁻¹) (by rw [Rat.cast_inv, abs_inv, abs_of_pos hx', inv_mul_cancel₀ hx'.ne']))
    ((map_smul_matrix_le _ _ _).trans h₁)
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul])
    (by rw [map_smul_of_isUnit hx.ne'.isUnit, h₃])
  rw [d.rationalVolume_smul hS t hx.ne', abs_of_pos hx'] at this
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hx' hXBound) (FiniteRankModel.dim_nonneg (M := A.M) (S.map t))
  have := sizeLogCost_nonneg (Fintype.card ι + Fintype.card ι')
  linarith

theorem degree_blockSum_ge (hS : A.Generated S) (hS' : A.Generated S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.rationalVolume S t₁ + d.rationalVolume S' t₂ - sizeLogCost (Fintype.card ι + Fintype.card ι') ≤
      d.rationalVolume (blockSum2 S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := generated_inf_kernel hS' t₂
  have hMapBlocksEqTop : (blockSum2 S S').map (fromBlocks t₁ t₃ 0 t₂) = blockSum2 ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨mem_top2 _, mem_top2 _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ mem_top2 _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - act2 A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ mem_top2 _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [arithmeticAction_fromBlocks, arithmeticAction_zero_apply, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, sum_elim_restrict_eq]
  have hKernelEq : blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ =
      blockSum2 S (S' ⊓ SubmoduleModel.Sub.comap2 t₂ ⊥) :=
    ext2 fun x => by
      simp only [mem_inf2, mem_comap2, mem_prod2, arithmeticAction_fromCols, arithmeticAction_zero_apply, zero_add, and_assoc]
  have top : d.rationalVolume (blockSum2 S (S' ⊓ SubmoduleModel.Sub.comap2 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.rationalVolume (blockSum2 S (S' ⊓ SubmoduleModel.Sub.comap2 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← rationalVolume_fromRows_zero_bottom d (κ' := κ') (generated_direct_sum hS hK) (fromCols t₁ t₃)]
    refine d.rationalVolume_congr_on (generated_direct_sum hS hK) fun x hx => ?_
    rw [mem_comap2, mem_bot2, arithmeticAction_sub_apply, arithmeticAction_fromBlocks, arithmeticAction_fromRows,
        arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_zero_apply,
      mem_bot2.1 (mem_comap2.1 (mem_prod2.1 hx).2.2), add_zero, sub_self]
  have mul := d.rationalVolume_mul_add_kernel (generated_direct_sum hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.rationalVolume_fromCols_of_map_le hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := rationalVolume_rightProjection_le d (generated_inf_kernel (generated_direct_sum hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [hKernelEq, top, hMapBlocksEqTop, rationalVolume_directSum_snd d generated_top generated_top,
      rationalVolume_fromCols_zero_left d hS hS'] at mul
  linarith

theorem map_scale_blockSum_inf_comap [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t (x • t')) ⊥).map (diagonal2 ι ι' x) =
      blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t t') ⊥ := by
  have : fromCols t (x • t') = fromCols t t' * diagonal2 ι ι' x := by simp [fromCols_mul_fromBlocks]
  rw [this, ← comap_comap2, map_inf_comap, map_blockSum_fromBlocks, map_smul_of_isUnit hx.isUnit, SubmoduleModel.Sub.map_one2,
    SubmoduleModel.Sub.map_one2]

theorem degree_scaleCols_le (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rationalVolume (blockSum2 S S') (fromCols t (x • t')) ≤ d.rationalVolume (blockSum2 S S') (fromCols t t') +
      FiniteRankModel.size2 S' * Real.log |(x : ℝ)| + sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have hx₁ : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hK := generated_inf_kernel (generated_direct_sum hS hS') (fromCols t t')
  have plus := d.rationalVolume_fromCols_of_map_le hS hS' t t' h
  have hDistSmul2 := d.rationalVolume_fromCols_of_map_le hS hS' t (x • t') ((map_smul_matrix_le _ _ _).trans h)
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * diagonal2 ι ι' x⁻¹ =
      x⁻¹ • fromCols 0 1 := by
    ext k (i | i) <;> simp [fromCols_mul_fromBlocks]
  have mul := rationalVolume_mul_of_fixed_kernel d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := diagonal2 ι ι' x⁻¹) fun y hy => by
    have h₀ := mem_bot2.1 (mem_comap2.1 hy.2)
    rw [snd, arithmeticAction_smul_apply, arithmeticAction_fromCols, arithmeticAction_zero_apply,
        arithmeticAction_one_apply, zero_add, smul_eq_zero_iff_right (inv_ne_zero hx₀)] at h₀
    rw [mem_comap2, mem_bot2, arithmeticAction_sub_apply, arithmeticAction_one_apply, arithmeticAction_fromBlocks, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have move := map_scale_blockSum_inf_comap (S := S) (S' := S') t (x • t') (inv_ne_zero hx₀)
  have commutant_bound_of_pow_sub := rationalVolume_le_sizeLogCost d hK (g := diagonal2 ι ι' x⁻¹) (s := diagonal2 ι ι' x)
    (by simp [fromBlocks_multiply, smul_smul, hx₀])
    (entriesBoundedBy_fromBlocks entriesBoundedBy_one entriesBoundedBy_zero entriesBoundedBy_zero
        (entriesBoundedBy_mono (entriesBoundedBy_smul entriesBoundedBy_one _)
      (by rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ hx₁)))
  have dim_le_mul_growthRate : FiniteRankModel.size2 (M := A.M) ((blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t t') ⊥).map
      (fromCols (0 : Matrix ι' ι ℚ) 1)) ≤ FiniteRankModel.size2 S' := FiniteRankModel.dim_mono <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_one_apply, zero_add]
    exact hy.1.2
  have := mul_le_mul_of_nonneg_right dim_le_mul_growthRate (Real.log_nonneg hx₁)
  rw [smul_smul, inv_mul_cancel₀ hx₀, one_smul] at move
  rw [snd, move, d.rationalVolume_smul hK _ (inv_ne_zero hx₀), Rat.cast_inv, abs_inv, Real.log_inv] at mul
  rw [Fintype.card_sum] at commutant_bound_of_pow_sub
  linarith

theorem degree_scaleMatrix_eq [DecidableEq ι] [DecidableEq ι'] (hS : A.Generated S) (hS' : A.Generated S') {x : ℚ} (hx : x ≠ 0) :
    d.rationalVolume (blockSum2 S S') (diagonal2 ι ι' x) =
      FiniteRankModel.size2 S' * Real.log |(x : ℝ)| := by
  rw [d.rationalVolume_blockDiagonal hS hS', d.rationalVolume_smul hS' _ hx, d.rationalVolume_one hS,
      d.rationalVolume_one hS', SubmoduleModel.Sub.map_one2, zero_add, zero_add]

theorem degree_scaleCols_add_eq [DecidableEq ι] (hS : A.Generated S) (hS' : A.Generated S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.rationalVolume (blockSum2 S S') (fromCols t (x • t')) +
        d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.rationalVolume (blockSum2 S S') (fromCols t t') +
        d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t t') ⊥) (fromCols (1 :
            Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        FiniteRankModel.size2 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have hFromColsEstimate := d.rationalVolume_mul_add_kernel (generated_direct_sum hS hS') (fromCols t t') (diagonal2 ι ι' x)
  have hScaledColsEstimate := d.rationalVolume_mul_add_kernel (generated_inf_kernel (generated_direct_sum hS hS') (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (diagonal2 ι ι' x)
  have hKernelEq : (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t (x • t')) ⊥) ⊓
      SubmoduleModel.Sub.comap2 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ = blockSum2 ⊥ (S' ⊓ SubmoduleModel.Sub.comap2 t' ⊥) :=
    ext2 fun y => by
      simp only [mem_inf2, mem_comap2, mem_prod2, mem_bot2, arithmeticAction_fromCols, arithmeticAction_zero_apply,
          arithmeticAction_one_apply, add_zero, arithmeticAction_smul_apply]
      rw [and_comm]
      refine and_congr_right fun h => ?_
      rw [h, map_zero, zero_add, smul_eq_zero_iff_right hx, and_iff_right S.1.zero_mem]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_smul, add_zero, zero_add,
    smul_zero] at hFromColsEstimate hScaledColsEstimate
  rw [map_blockSum_fromBlocks, map_smul_of_isUnit hx.isUnit, SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2,
      degree_scaleMatrix_eq d hS hS' hx] at hFromColsEstimate
  rw [hKernelEq, map_scale_blockSum_inf_comap t t' hx, degree_scaleMatrix_eq d generated_bot
      (generated_inf_kernel hS' t') hx] at hScaledColsEstimate
  rw [FiniteRankModel.dim_eq_map_add_ker t' S'] at hFromColsEstimate
  linarith

end DegreeEstimates2
end AuxiliaryTheory
