/- Reading edition
Proves additivity of integer and rational volumes over block diagonal matrices and bounds
augmented rational matrix volumes using restricted volumes and individual row estimates.
-/

module

public import P.Auxiliary.R.RestrictedHeightEstimates
public import P.Auxiliary.S.SymmetricPowerJetAndSectionSpaces
public import P.Auxiliary.P.PrimeDivisorsAndCodimensionProfiles
import P.Auxiliary.R.RationalVolumeBlockEstimates
import P.Auxiliary.C.ConeSubmoduleReindexing
import P.Auxiliary.B.BlockDiagonalActionsOnStacks

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
  [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem intMatrixCast_blockDiagonal (t : J → Matrix κ ι ℤ) :
    intMatrixCast ℚ (blockDiagonal t) = blockDiagonal fun j => intMatrixCast ℚ (t j) := blockDiagonal_map t _ Int.cast_zero

theorem volume_stack_blockDiagonal {S : J → A.M.Sub ι} (hS : ∀ j, A.Generated (S j)) (t : J → Matrix κ ι ℤ) :
    d.volume3 (SubmoduleModel.Sub.stack S) (blockDiagonal t) = ∑ j, d.volume3 (S j) (t j) := by
  have hBlockDiagonalStackEq : commutant_bound_of_pow_sub (blockDiagonal t) (SubmoduleModel.Sub.stack S) =
      SubmoduleModel.Sub.stack fun j => commutant_bound_of_pow_sub (t j) (S j) := by
    rw [commutant_bound_of_pow_sub, intMatrixCast_blockDiagonal, map_stack_blockDiagonal]
  have hBlockDiagonalStackMap : nsmul_eq_zero_of_mem_kernel (blockDiagonal t) (SubmoduleModel.Sub.stack S) =
      SubmoduleModel.Sub.stack fun j => nsmul_eq_zero_of_mem_kernel (t j) (S j) := by
    rw [nsmul_eq_zero_of_mem_kernel, intMatrixCast_blockDiagonal, ← pi_bot, comap_stack_blockDiagonal, ← pi_inf]
  have localDefect : ∀ ℓ, A.localDefect ℓ (blockDiagonal t) (SubmoduleModel.Sub.stack S) = ∑ j, A.localDefect ℓ (t j) (S j) := fun ℓ => by
    rw [ArithmeticModel.localDefect, show SubmoduleModel.Sub.map _ _ = _ from hBlockDiagonalStackEq, lift_stack,
        lift_stack, map_stack_blockDiagonal, MeasuredSystem.rel_stack]
    exact ENNReal.toReal_sum fun j _ => extendedLocalDefect_ne_top ℓ (d.summable _ _ (hS j))
  have tau : A.tau2 (blockDiagonal t) (SubmoduleModel.Sub.stack S) = ∑ j, A.tau2 (t j) (S j) := by
    simp only [ArithmeticModel.tau2, localDefect, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun j _ => summable_log_mul_localDefect (d.summable _ _ (hS j))
  rw [DegreeTheory.volume3, hBlockDiagonalStackEq, hBlockDiagonalStackMap, tau, d.deg_stack hS, d.deg_stack fun j =>
      generated_inf_ker _ (hS j),
    d.deg_stack fun j => generated_map _ (hS j)]
  simp only [DegreeTheory.volume3, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem rationalVolume_stack_blockDiagonal {S : J → A.M.Sub ι} (hS : ∀ j, A.Generated (S j)) (t : J → Matrix κ ι ℚ) :
    d.rationalVolume (SubmoduleModel.Sub.stack S) (blockDiagonal t) = ∑ j, d.rationalVolume (S j) (t j) := by
  let N : ℤ := denominatorProduct (blockDiagonal t)
  have hN₀ : N ≠ 0 := Int.natCast_ne_zero.2 (denominatorProduct_pos _).ne'
  let t' : J → Matrix κ ι ℤ := fun j => of fun k i => clearDenominators (blockDiagonal t) (k, j) (i, j)
  have cast : ∀ j, intMatrixCast ℚ (t' j) = (N : ℚ) • t j := fun j => by
    ext k i
    simpa [N, t'] using congrFun (congrFun (intMatrixCast_clearDenominators (blockDiagonal t)) (k, j)) (i, j)
  rw [d.rationalVolume_of_clear_denominator (generated_finite_product hS) hN₀ (t' := blockDiagonal t')
    (by rw [intMatrixCast_blockDiagonal, ← blockDiagonal_smul]; exact congrArg _ (funext cast)), volume_stack_blockDiagonal d hS,
    map_stack_blockDiagonal, FiniteRankModel.dim_prod, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (d.rationalVolume_of_clear_denominator (hS j) hN₀ (cast j)).symm

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem rationalVolume_scaled_row_bound (h₀ : A.Generated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit} (hU : A.Generated U)
    {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : entriesBoundedBy t (q / c : ℚ)) :
    d.rationalVolume (blockSum2 S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - FiniteRankModel.size2 U) * Real.log c +
        FiniteRankModel.size2 U * Real.log q +
      d.rationalVolume S₀ t - d.restrictedVolume S₀ t U + 3 * sizeLogCost (2 * Fintype.card ι + 1) := by
  have e : fromCols (c • t) (q • (1 : Matrix Unit Unit ℚ)) = c • fromCols t ((q / c) • 1) := by
    ext k (i | i) <;> simp [mul_div_cancel₀ _ hc.ne']
  have top : (blockSum2 S₀ U).map (fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ))) = ⊤ := by
    rw [map_blockSum_fromCols, ht, top_sup_eq]
  have h := (abs_le.1 (d.restrictedHeight_block_error_le h₀ ht hU (div_pos hq hc) hn)).2
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.2 hq).ne' hc'.ne'] at h
  rw [e, d.rationalVolume_smul (generated_direct_sum h₀ hU) _ hc.ne', top, show FiniteRankModel.size2 (⊤ : A.M.Sub Unit) = 1 from A.mass,
    abs_of_pos hc']
  linarith

theorem rationalVolume_le_sum_row_volumes {Γ : A.M.Sub ι'} (hΓ : A.Generated Γ) (h₀ : A.Generated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    {U : J → A.M.Sub Unit} (hU : ∀ j, A.Generated (U j)) {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ}
    (hc : ∀ j, c j ≠ 0) (hg : ∀ j, entriesBoundedBy (g j) 1) (hMapEq12 : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((blockSum2 Γ (LocalModels.productSub U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.rationalVolume (blockSum2 Γ (LocalModels.productSub U)) (fromCols r (q • 1)) ≤ ∑ j,
        d.rationalVolume (blockSum2 S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * sizeLogCost ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  have hS := generated_direct_sum hΓ (generated_sigma_tensor hU)
  let B : J → Matrix (ι ⊕ Unit) (ι' ⊕ J) ℚ := fun j => fromBlocks (g j) 0 0 (coordinateMatrix ℚ fun _ => j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := of fun p => B p.2 p.1
  let T : J → Matrix Unit (ι ⊕ Unit) ℚ := fun j => fromCols (c j • t) (q • 1)
  have hBlockDiagonalMulGEq : blockDiagonal T * G = coordinateMatrix ℚ (Prod.snd : Unit × J → J) * fromCols r (q • 1) := by
    ext ⟨k, j⟩ i
    have : (blockDiagonal T * G) (k, j) i = (T j * B j) k i := by
      simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, G]
    rw [this, coordinateMatrix_mul, fromCols_mul_fromBlocks]
    cases i <;> simp [hr, coordinateMatrix, one_apply, eq_comm]
  have norm : entriesBoundedBy G 1 := fun p => DegreeEstimates2.entriesBoundedBy_fromBlocks
      (hg p.2) DegreeEstimates2.entriesBoundedBy_zero DegreeEstimates2.entriesBoundedBy_zero
    (fun k i => by rw [coordinateMatrix]; split_ifs <;> simp) p.1
  have le : (blockSum2 Γ (LocalModels.productSub U)).map G ≤ SubmoduleModel.Sub.stack fun j => blockSum2 S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_pi2.2 fun j => ?_
    change act2 A.M.W (B j) x ∈ _
    rw [arithmeticAction_fromBlocks, arithmeticAction_zero_apply, arithmeticAction_zero_apply, add_zero,
        zero_add, coordinateMatrix_action]
    exact ⟨hMapEq12 j ⟨_, hx.1, rfl⟩, DegreeEstimates2.mem_sigmaTensor_iff.1 hx.2 j⟩
  have top' : (SubmoduleModel.Sub.stack fun j => blockSum2 S₀ (U j)).map (blockDiagonal T) = ⊤ := by
    rw [map_stack_blockDiagonal, ← pi_top]
    congr 1
    funext j
    rw [map_blockSum_fromCols, map_smul_of_isUnit (hc j).isUnit, ht, top_sup_eq]
  have snd : Function.Injective (Prod.snd : Unit × J → J) := Prod.snd_injective
  have mon := d.degree_le_of_bounded_shear (generated_finite_product fun j => generated_direct_sum h₀ (hU j)) hS (t :=
      blockDiagonal T) (t' := blockDiagonal T * G)
    one_pos norm le (by rw [sub_self, comap_zero2]; exact le_top)
    (by rw [top', hBlockDiagonalMulGEq, ← SubmoduleModel.Sub.map_map2, top, SubmoduleModel.Sub.map_top_of_rightInverse
        (coordinateMatrix_mul_transpose snd)])
  have perm := d.rationalVolume_reindex (Equiv.refl _) (Equiv.uniqueProd J Unit).symm hS (fromCols r (q • 1))
  rw [SubmoduleReindexing.perm_matrix_refl] at perm
  rw [rationalVolume_stack_blockDiagonal d fun j => generated_direct_sum h₀ (hU j), hBlockDiagonalMulGEq,
      coordinateMatrix_mul, Real.log_one, mul_zero, add_zero, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at mon
  exact perm.ge.trans mon

omit [DecidableEq J] in
theorem exists_edge_slope_lower_bound (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, entriesBoundedBy t (q / c j : ℚ) := by
  obtain ⟨q, hq⟩ := Finite.exists_le fun p : J × ι => |t () p.2| * c p.1
  refine ⟨max q 1, lt_max_of_lt_right one_pos, fun j k i => ?_⟩
  rw [← Rat.cast_abs, Rat.cast_le, le_div_iff₀ (hc j)]
  exact le_max_of_le_left (hq (j, i))

end FourPointHeights
end AuxiliaryTheory
