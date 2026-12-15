/- Reading edition
Proves involutivity of tag negation and rank duality, transfers row domination to dual
column domination, and relates compatibility shifts, scaling, and products.
-/

module

public import P.Auxiliary.W.WeightedPlanarTensorCalculus

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TaggedRankDuality

variable {C R A B : Type}

theorem tag_neg_neg (a : Tag C) : a.neg2.neg2 = a := by simp [Tag.neg2]

theorem dual_dual_rank_apply (r : TaggedMatrixRank C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : r.reflect2.reflect2.N b a m = r.N b a m := by
  rw [OrderedMatrixRank.dual_rank_apply, OrderedMatrixRank.dual_rank_apply, Matrix.transpose_transpose]
  congr 1 <;> funext _ <;> exact tag_neg_neg _

theorem dual_column_dominated_of_row {r : TaggedMatrixRank C R} {τ t₀ : R} (h : r.RowDominatedBy τ t₀) :
    r.reflect2.ColumnDominatedBy τ t₀ := by
  intro ι κ _ _ b a m c
  rw [OrderedMatrixRank.dual_rank_apply, OrderedMatrixRank.dual_rank_apply]
  convert h (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose (-c) using 2 <;> funext o <;> cases o <;> rfl

theorem dual_up (e : Compatibility A) (c : ℝ) : (e.up c).reflect2 = e.reflect2.up c := rfl

theorem scale_up (e : Compatibility A) (c t : ℝ) : (e.up c).scale_transfer_props t = (e.scale_transfer_props t).up (t * c) := by
  simp only [Compatibility.up, Compatibility.scale_transfer_props, mul_add]
  rfl

theorem scale_scale (e : Compatibility A) (s t : ℝ) : (e.scale_transfer_props s).scale_transfer_props t =
    e.scale_transfer_props (t * s) := by
  simp only [Compatibility.scale_transfer_props, smul_smul, mul_assoc]

theorem scale_mul (e : Compatibility A) (f : Compatibility B) (t : ℝ) : (e.mul f).scale_transfer_props t =
    (e.scale_transfer_props t).mul (f.scale_transfer_props t) := by
  simp only [Compatibility.scale_transfer_props, Compatibility.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem up_mul_up (e : Compatibility A) (f : Compatibility B) (c d : ℝ) : (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [Compatibility.up, Compatibility.mul]
  congr 1
  ring

end AuxiliaryTheory.PlanarValuation.TaggedRankDuality
