/- Reading edition
Decomposes Frobenius pullbacks into residue classes to prove growth rate preservation,
degree scaling, and compatibility with generic fibers and jets.
-/

module

public import P.Auxiliary.T.TruncatedFamiliesAndCoordinateChanges
public import P.Auxiliary.R.ResiduePullbackAndFrobeniusSaturation

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialTruncation
open SubmoduleModel.Sub FiniteRankModel
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M) (Λ : FrobeniusData K)

theorem dim_pull_eq_sum (e : ℕ) : size2 ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, size2 (𝔟.b (residueCount Λ.q r e)) :=
    dimension_pull Λ.q_pos 𝔟.b e

theorem dim_pull_succ_sub (e : ℕ) :
    size2 ((𝔟.pull Λ).b (e + 1)) - size2 ((𝔟.pull Λ).b e) = size2 (𝔟.b (e / Λ.q + 1)) - size2 (𝔟.b (e / Λ.q)) := by
  rw [dim_pull_eq_sum, dim_pull_eq_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (residue_count_succ_cases Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(residue_count_succ_cases Λ.q_pos r e).2 hr, sub_self]

theorem growthRate_pull : (𝔟.pull Λ).growthRate = 𝔟.growthRate := by
  simp only [SaturatedFamily.growthRate, dim_pull_succ_sub]
  exact Function.Surjective.iSup_comp (f := fun e => e / Λ.q)
    (fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => size2 (𝔟.b (m + 1)) - size2 (𝔟.b m)

theorem pull_defect_at_multiple (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).growthRate - size2 ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.growthRate - size2 (𝔟.b m)) := by
  rw [growthRate_pull, dim_pull_eq_sum, Finset.sum_congr rfl fun r _ => by rw [residue_count_mul r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem hasFiniteDegree_pull_iff : (𝔟.pull Λ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← pull_defect_at_multiple]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).monotone_growth_deficit (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (pull_defect_at_multiple 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)

theorem pull_growth_and_degree : (𝔟.pull Λ).degree4 = Λ.q * 𝔟.degree4 := by
  by_cases h : 𝔟.HasFiniteDegree
  · have h' := ((hasFiniteDegree_pull_iff 𝔟 Λ).2 h).tendsto_pairing.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (pull_defect_at_multiple 𝔟 Λ)) (h.tendsto_pairing.const_mul _)
  · rw [SaturatedFamily.degree4, SaturatedFamily.degree4, Real.iSup_of_not_bddAbove h,
      Real.iSup_of_not_bddAbove (mt (hasFiniteDegree_pull_iff 𝔟 Λ).1 h), mul_zero]

theorem evalRow_submatrix_stepIndex (p : K × K) (e : ℕ) (r : Fin Λ.q) : (evalRow p e).submatrix id (stepIndex e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (residueCount Λ.q r e - 1))) • evalRow (Λ.φ p.1, Λ.φ p.2) (residueCount Λ.q r e) := by
  ext _ j
  have h := (lt_residue_count_iff r.2).1 (show residueCount Λ.q r e - 1 < residueCount Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩ : ∃ d, residueCount Λ.q r e - 1 = j + d := ⟨residueCount Λ.q r e - 1 - j, by have := j.2; omega⟩
  have he : e - 1 - (Λ.q * j + r) = e - 1 - r - Λ.q * (j + d) + Λ.q * d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, evalRow, stepIndex, Matrix.smul_apply, Λ.action_eq_iff_eventually, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring

theorem generic_fiber_pull {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).eval2 p = 𝔟.eval2 (Λ.φ p.1, Λ.φ p.2) := by
  refine eq_of_le_of_dim_le2 (iSup_le fun e => ?_) ?_
  · refine (congrArg (SubmoduleModel.Sub.map _) (pull_eq_reindexed_stack 𝔟.b e)).trans_le
      (map_blockProduct_le (step_index_bijective Λ.q_pos e) fun r => ?_)
    rw [evalRow_submatrix_stepIndex]
    exact (map_smul_matrix_le _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (evalRow (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [SaturatedFamily.dim_eval_eq_growthRate _ hp, SaturatedFamily.dim_eval_eq_growthRate _ (frobenius_pair_ne_zero Λ hp),
      growthRate_pull]

theorem linearForm_pow_eq_expand (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : linearForm g i ^ Λ.q =
    expand K Λ.q (linearForm (g.map Λ.φ) i) :=
  linear_pow_eq_expand_frobenius Λ (g i 0) (g i 1)

theorem trunc_symPowMatrix_residue_block (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * symPowMatrix g (Λ.q * m)).submatrix (stepIndex n r') (stepIndex _ r) =
      (linearForm g 0 ^ (r : ℕ) * linearForm g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (residueCount Λ.q r' n) (residueCount Λ.q r (Λ.q * m)) * symPowMatrix (g.map Λ.φ) (residueCount Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [trunc_mul_coordChange, trunc_mul_coordChange]
  refine coeff_matrix_mul_expand_submatrix (f := fun j => linearForm g 0 ^ (stepIndex _ r j :
      ℕ) * linearForm g 1 ^ (Λ.q * m - 1 - stepIndex _ r j))
    (natDegree_coordChange_column_lt g r) (fun j => ?_) n r'
  have hm := residue_count_mul r.2 m
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : residueCount Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [stepIndex, h₁, h₂, map_mul, _root_.map_pow, ← linearForm_pow_eq_expand, ← pow_mul, pow_add]
  ring

theorem jets_pull_chart {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).jets g n = StructuralData.pull Λ.q (𝔟.jets (g.map Λ.φ)) n := by
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine eq_of_le_of_dim_le2 (iSup_le fun e => ?_) ?_
  · refine (monotone_truncated_images (chart2 _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (SubmoduleModel.Sub.map _) (comap_coordChange_eq_map_inv hg _)).trans
        (SubmoduleModel.Sub.map_map2 _ _ _)).trans_le ?_
    refine map_pull_le_of_submatrix Λ.q_pos fun r' r => ?_
    rw [trunc_symPowMatrix_residue_block, ← Matrix.inv_eq_left_inv hinv]
    refine (map_smul_matrix_le _ _ _).trans ?_
    rw [← SubmoduleModel.Sub.map_map2, ← comap_coordChange_eq_map_inv hg']
    exact le_iSup (fun e => ((𝔟.b e).comap2 (symPowMatrix (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [dimension_pull Λ.q_pos, val_jet _ hg, val_jet _ hg', growthRate_pull, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_residue_count Λ.q_pos, le_refl]

theorem chartMatrix_up_one_row_zero (s : OnePoint K) : chartMatrix (Λ.up 1 s) = (chartMatrix s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [chartMatrix, FrobeniusData.up]

end PolynomialTruncation
end LocalModels
end AuxiliaryTheory
