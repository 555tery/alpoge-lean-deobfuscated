/- Reading edition
Defines admissible coordinate labels and rank-preserving embeddings, then represents
filtration cuts and their matrix sums or preimages using embedded coordinate labels.
-/

module

public import P.Auxiliary.M.MutualComparabilityOfIntervalModels
public import P.Auxiliary.K.KroneckerProductRankInequalities
public import P.Auxiliary.P.PartitionPathGaussianFiltrations

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ProductRank
open SubmoduleModel.Sub

variable {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex}
    (F : CoordinateExtension r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def IsCoordinateColumn (u : F.C) : Prop := u = F.pc PartitionPath.topPath ∨ ∃ x b, IsAdmissible I x ∧
    0 < quantileNorm I x ∧ u = F.cellChoice x b
def IsCoordinateRow (τ : F.R) : Prop := τ = F.pr PartitionPath.topPath ∨ ∃ x b, IsAdmissible I x ∧ 0 < quantileNorm I x ∧ τ = F.sτ x b

theorem rank_one_top_path_eq_card (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (level2 0 fun _ => F.pr PartitionPath.topPath) (level2 0 fun _ => F.pc PartitionPath.topPath) (1 : Matrix μ μ ℚ) : ℝ) =
      Fintype.card μ := by
  have h := F.identity_columns_formula (ρ := μ) (Empty.elim : Empty → F.C) 0 0 le_rfl fun i => i.elim
  rw [Real.exp_zero, sub_self, zero_mul, zero_add,
    ← F.r.reindex3 _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl μ)] at h
  exact h

theorem identity_columns_formula [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, IsCoordinateColumn F (a i)) (v : Matrix μ ι ℚ) :
    ColumnAffinePadding F.r (F.pc PartitionPath.topPath) (F.pr PartitionPath.topPath) a v := fun c hc =>
        F.identity_columns_formula a v c hc ha

theorem coordinate_rows_rank_bound [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, IsCoordinateRow F (b k)) (v : Matrix κ μ ℚ) :
    RowAffinePadding F.r (F.pc PartitionPath.topPath) (F.pr PartitionPath.topPath) b v := fun c hc =>
        F.coordinate_rows_rank_bound b v c hc hb

structure CoordinateRankEmbedding {C R : Type} (r : TaggedMatrixRank C R) (mapC : F.C → C) (fr : F.R → R) : Prop where
  symmetry2 : r.IsEigen
  rank_eq3 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C) (m : Matrix κ ι ℚ),
    r.N (Tag.map fr ∘ b) (Tag.map mapC ∘ a) m = F.r.N b a m
  column_equiv : ∀ u, IsCoordinateColumn F u → r.ColumnDominatedBy (mapC u) (mapC (F.pc PartitionPath.topPath))
  row_equiv : ∀ τ, IsCoordinateRow F τ → r.RowDominatedBy (fr τ) (fr (F.pr PartitionPath.topPath))

variable {F} {C R : Type} {r : TaggedMatrixRank C R} {mapC : F.C → C} {fr : F.R → R} {ρ : RankRealization r}

def IsCoordinateSubspace (mapC : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : UnitIntervalModel ρ c₀ t₀) (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, IsCoordinateColumn F u ∧ IsCoordinateRow F τ ∧ U = commutant_bound_of_pow_sub W (mapC u) ∧
      U = nsmul_eq_zero_of_mem_kernel W (fr τ)

theorem gaussian_tail_zero_eq_zero_or_one (b : ℝ) : gaussianTail 0 b = 0 ∨ gaussianTail 0 b = 1 := by
  unfold gaussianTail
  by_cases hb : b ≤ 0
  · right; simp [hb]
  · left; simp [hb]

namespace CoordinateRankEmbedding
variable (E : CoordinateRankEmbedding F r mapC fr) (W : UnitIntervalModel ρ (mapC (F.pc PartitionPath.topPath))
    (fr (F.pr PartitionPath.topPath)))
include E

theorem one_eq_exp (b : Tag F.R) (a : Tag F.C) : r.one2 (b.map fr) (a.map mapC) = F.r.one2 b a :=
  congrArg NNReal.toReal (E.rank_eq3 (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem dim_sigma_col_read_eq_rank {a : ι → F.C} (ha : ∀ i, IsCoordinateColumn F (a i)) (q : Matrix μ ι ℚ) :
    FiniteRankModel.size2 (M := W.N) (span2 q fun i => commutant_bound_of_pow_sub W (mapC (a i))) =
        F.r.N (level2 0 fun _ => F.pr PartitionPath.topPath) (level2 0 a) q := by
  rw [ProductRank.dim_sigma_col_read_eq_rank (fun i => E.column_equiv _ (ha i)), ← E.rank_eq3]
  rfl

theorem dim_jump_row_read_eq_rank [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, IsCoordinateRow F (b k)) (p : Matrix κ μ ℚ) :
    FiniteRankModel.size2 (M := W.N) (importedIteratedJumpAckermannBound p fun k => nsmul_eq_zero_of_mem_kernel W (fr (b k))) =
      Fintype.card μ - F.r.N (level2 0 b) (level2 0 fun _ => F.pc PartitionPath.topPath) p := by
  rw [ProductRank.dim_jump_row_read_eq_rank (fun k => E.row_equiv _ (hb k)), ← rank_one_top_path_eq_card F μ, ← E.rank_eq3, ← E.rank_eq3]
  rfl

theorem dim_top : FiniteRankModel.size2 (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.dim_jump_row_read_eq_rank W (μ := Unit) (b := (Empty.elim : Empty → F.R)) (fun k => k.elim) 0
  simpa [cutOut_of_isEmpty, F.r.zero] using h

theorem gaussian_realizable_mapped_shift (h : PartitionFiltrationModel r₀) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) :
    IsGaussianRealizable r (fun (_ : Bool) y => mapC (F.pc (shift3 x y))) (fun _ y => fr (F.pr (shift3 x y)))
      fun _ _ => PartitionPath.quantileInner I x x := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.comparable_self
  refine ⟨q, ξ, r', hf, hG, fun b a m => ?_⟩
  rw [← hN, ← F.agree _ _ _ (fun _ => hx.shift3 _) fun _ => hx.shift3 _, ← E.rank_eq3]
  rfl

theorem cut_is_coordinate_subspace (h : PartitionFiltrationModel r₀) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (b : ℝ) :
    IsCoordinateSubspace mapC fr W (W.read Unit (ρ.cut2 ⟨fr (F.pr PartitionPath.topPath), 0⟩ (fun y =>
        mapC (F.pc (shift3 x y))) 0 b)) := by
  have h0 : shift3 x 0 = PartitionPath.topPath := ite_eq_left le_rfl
  have hF := E.gaussian_realizable_mapped_shift h hx
  have hc : ∀ _ : Bool, mapC (F.pc (shift3 x 0)) = mapC (F.pc PartitionPath.topPath) := fun _ => by rw [h0]
  have hr : ∀ _ : Bool, fr (F.pr (shift3 x 0)) = fr (F.pr PartitionPath.topPath) := fun _ => by rw [h0]
  rcases (Real.sqrt_nonneg (PartitionPath.quantileInner I x x)).eq_or_lt with hσ | hσ
  · have hb := K_le_cut_out_le_sup ρ ⟨fr (F.pr PartitionPath.topPath), 0⟩ (fun y => mapC (F.pc (shift3 x y))) 0 b
    rw [h0] at hb
    have hl := dim_read_eq_rel W le_sup_right ((pow_unit _).le.trans hb.1) (hb.2.trans (pow_unit _).ge)
    rw [pow_unit, hF.rel_cut_eq hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases gaussian_tail_zero_eq_zero_or_one b with e | e <;> rw [e] at hl
    · exact .inl (FiniteRankModel.eq_of_le_of_dim_le bot_le (by simp [hl, FiniteRankModel.dim_bot])).symm
    · exact .inr (.inl (FiniteRankModel.eq_of_le_of_dim_le le_top (by simp [hl, E.dim_top W])))
  · have hu : IsCoordinateColumn F (F.cellChoice x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hτ : IsCoordinateRow F (F.sτ x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hs := F.source x b hx hσ
    have ht := F.target x b hx hσ
    refine .inr (.inr ⟨_, _, hu, hτ, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩)
    · exact hF.U_sup_eq_cut hc hr ρ E.symmetry2 true (Real.sqrt_pos.1 hσ)
        ⟨E.column_equiv _ hu, fun y hy => (E.one_eq_exp ⟨_, 0⟩ ⟨_, 0⟩).trans_le (hs.kill y hy),
          hs.mass.trans_eq (E.one_eq_exp ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
    · exact hF.inf_sup_eq_cut hc hr ρ E.symmetry2 true (Real.sqrt_pos.1 hσ)
        ⟨E.row_equiv _ hτ, fun y hy => (E.one_eq_exp ⟨_, 0⟩ ⟨_, 0⟩).trans_le (ht.kill y hy),
          ht.mass.trans_eq (E.one_eq_exp ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
end CoordinateRankEmbedding

variable {W : UnitIntervalModel ρ (mapC (F.pc PartitionPath.topPath)) (fr (F.pr PartitionPath.topPath))}

theorem exists_column_sum_representation {U : ι → W.N.Sub Unit} (hU : ∀ i, IsCoordinateSubspace mapC fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, IsCoordinateColumn F (a i)) ∧ span2 q U = span2 q' fun i =>
        commutant_bound_of_pow_sub W (mapC (a i)) := by
  have : ∀ i, ∃ (u : F.C) (v : μ → ℚ), IsCoordinateColumn F u ∧ mapVector (fun m => q m i) (U i) =
      mapVector v (commutant_bound_of_pow_sub W (mapC u)) := fun i => by
    rcases hU i with h | h | ⟨u, τ, hu, -, h, -⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (SubmoduleModel.Sub.map_bot2 _).trans (le_bot_iff.1 (map_le_iff_le_comap3.2 (le_top.trans (comap_zero2 _).ge))).symm
    · exact ⟨_, _, .inl rfl, by rw [h, col_read_base_eq_top]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha hWitness using this
  exact ⟨a, fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => hWitness i⟩

theorem exists_row_preimage_representation {K : κ → W.N.Sub Unit} (hK : ∀ k, IsCoordinateSubspace mapC fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, IsCoordinateRow F (b k)) ∧ importedIteratedJumpAckermannBound p K =
        importedIteratedJumpAckermannBound p' fun k => nsmul_eq_zero_of_mem_kernel W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), IsCoordinateRow F τ ∧
      (K k).comap2 (fun _ m => p k m) = (nsmul_eq_zero_of_mem_kernel W (fr τ)).comap2 fun _ m => v m := fun k => by
    rcases hK k with h | h | ⟨u, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, row_read_base_eq_bot]⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (comap_top2 _).trans (comap_zero2 _).symm
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb hWitness using this
  exact ⟨b, v, hb, Finset.inf_congr rfl fun k _ => hWitness k⟩

end AuxiliaryTheory.PlanarValuation.ProductRank
