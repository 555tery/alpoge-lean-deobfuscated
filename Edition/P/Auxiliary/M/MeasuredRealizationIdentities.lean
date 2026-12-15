/- Reading edition
Establishes lattice identities and comparison formulas for measured realizations,
including invariance under repeated indices and exponential scaling under shifts of row or
column tags.
-/

module

public import P.Auxiliary.M.MatrixRankModelsAndRayInfima
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps
public import P.Auxiliary.T.TaggedLatticeApproximationAndSplitting

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.LatticeInterpolation

def unitRelativeMeasure (M : StrictMeasuredSystem.{0} ℚ) : RelativeMeasure (M.toSubmoduleModel.Sub Unit) where
  rel := M.rel
  of_le := M.rel_eq_zero_of_le
  inf := M.rel_refl
  sup A B := by simpa only [SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_one] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

section cmFieldPropertiesProof
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixRank C R} {ι κ integerShift : Type}
  [Fintype ι] [Fintype κ] [Fintype integerShift]

theorem ones_map_eq_sup {M : SubmoduleModel.{0} ℚ} (U : ι → M.Sub Unit) : span2 (fun _ _ => 1) U = univ.sup U := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun i => (congrArg (SubmoduleModel.Sub.map · (U i)) e).trans (SubmoduleModel.Sub.map_one2 _))

theorem ones_comap_eq_inf {M : SubmoduleModel.{0} ℚ} (K : κ → M.Sub Unit) : importedIteratedJumpAckermannBound (fun _ _ =>
    1) K = univ.inf K := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun k => (congrArg (SubmoduleModel.Sub.comap2 · (K k)) e).trans (SubmoduleModel.Sub.comap_one _))

theorem compare_high_inf_low_sup_base (ρ : RankRealization r) (ρ' : RankRealization r') (b₀ : integerShift → R) (a : ι → C) (b : κ → R) :
    ρ.CorrespondingSubmodules ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := RankRealization.CorrespondingSubmodules.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b (fun (_ : Unit) _ => 1) (fun _ _ => 1)
    (1 : Matrix Unit Unit ℚ)
  rwa [ones_map_eq_sup, ones_map_eq_sup, ones_comap_eq_inf, ones_comap_eq_inf, SubmoduleModel.Sub.map_one2,
      SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.pow_unit,
    SubmoduleModel.Sub.pow_unit] at h

theorem compare_U_sup_base (ρ : RankRealization r) (ρ' : RankRealization r') (b₀ : integerShift → R) (u : C) :
    ρ.CorrespondingSubmodules ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [RankRealization.high, RankRealization.low] using compare_high_inf_low_sup_base ρ ρ' b₀ (fun _ : Unit =>
      u) (Empty.elim : Empty → R)

theorem compare_high_inf_K_sup_base (ρ : RankRealization r) (ρ' : RankRealization r') (b₀ : integerShift → R) (a : ι → C) (k : R) :
    ρ.CorrespondingSubmodules ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa [RankRealization.low] using compare_high_inf_low_sup_base ρ ρ' b₀ a (fun _ : Unit => k)

theorem high_option (ρ : RankRealization r) (u : C) (a : ι → C) : ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a :=
  le_antisymm
    (Finset.sup_le fun o _ => o.rec le_sup_left fun i => le_sup_of_le_right (le_sup (f := ρ.U ∘ a) (mem_univ i)))
    (sup_le (le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ none))
      (Finset.sup_le fun i _ => le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ (some i))))

theorem low_option (ρ : RankRealization r) (k : R) (b : κ → R) : ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b :=
  le_antisymm (le_inf (inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ none))
      (Finset.le_inf fun i _ => inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ (some i))))
    (Finset.le_inf fun o _ => o.rec inf_le_left fun i => inf_le_of_right_le (inf_le (mem_univ i)))

theorem high_pair (ρ : RankRealization r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [RankRealization.high, Finset.univ_fin2]

theorem low_pair (ρ : RankRealization r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [RankRealization.low, Finset.univ_fin2]

theorem rank_nonneg3 (r : OrderedMatrixRank C R) (b : κ → R) (a : ι → C) : 0 ≤ r.onesRank b a := NNReal.coe_nonneg _

theorem rank_repeat_column (ρ : RankRealization r) (b : κ → R) (a : ι → C) (i : ι) :
    r.onesRank b (fun o : Option ι => o.elim (a i) a) = r.onesRank b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.rel_high_low_eq_ofReal _ _).symm.trans (Eq.trans ?_ (ρ.rel_high_low_eq_ofReal _ _)))
  rw [high_option, sup_eq_right.2 (show ρ.U (a i) ≤ ρ.high a from le_sup (f := ρ.U ∘ a) (mem_univ i))]

theorem rank_repeat_row (ρ : RankRealization r) (b : κ → R) (a : ι → C) (k : κ) :
    r.onesRank (fun o : Option κ => o.elim (b k) b) a = r.onesRank b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.rel_high_low_eq_ofReal _ _).symm.trans (Eq.trans ?_ (ρ.rel_high_low_eq_ofReal _ _)))
  rw [low_option, inf_eq_right.2 (show ρ.low b ≤ ρ.K (b k) from inf_le (mem_univ k))]

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : RankRealization r) (ρ' : RankRealization r')
include hN

theorem rel_inf_sup_eq_of_row_le (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have word : ∀ {r : OrderedMatrixRank C R} (ρ : RankRealization r),
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) =
        ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b))
          (ρ.U u ⊔ ρ.low b ⊔ (ρ.high ![u₀, u] ⊓ ρ.K k ⊔ ρ.low b)) := fun ρ =>
    (unitRelativeMeasure ρ.M).rel_sup_restrict_to_inf
      (inf_le_left.trans (sup_le_sup_right (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 0)) _))
      (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 1)) ((inf_le (mem_univ i)).trans (ρ.monoRight hi))
  rw [word, word, RankRealization.CorrespondingSubmodules.rel_eq_of_mem_graphClosure hN
      ((compare_U_sup_base ρ ρ' b u₀).inf (compare_U_sup_base ρ ρ' b u₁))
    ((compare_U_sup_base ρ ρ' b u).sup (compare_high_inf_K_sup_base ρ ρ' b _ k)), ENNReal.coe_one, one_mul]

theorem rel_sup_inf_eq_of_column_le (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  let b : Unit → R := fun _ => k₀
  have word : ∀ {r : OrderedMatrixRank C R} (ρ : RankRealization r),
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) =
        ρ.M.rel (ρ.high (fun _ : Unit => u) ⊓ ρ.K k ⊔ ρ.low b)
          ((ρ.high a ⊓ ρ.K k₀ ⊔ ρ.low b) ⊔ (ρ.high a ⊓ ρ.K k₁ ⊔ ρ.low b)) := fun ρ => by
    have e : ρ.high (fun _ : Unit => u) = ρ.U u := by simp [RankRealization.high]
    rw [e, ← sup_sup_distrib_right, inf_comm (ρ.U u), inf_comm (ρ.high a), inf_comm (ρ.high a)]
    exact (unitRelativeMeasure ρ.M).rel_eq_rel_sup_of_inf_le (S := ρ.high a)
      (inf_le_right.trans ((ρ.monoLeft hi).trans (le_sup (f := ρ.U ∘ a) (mem_univ i))))
      (sup_le inf_le_right inf_le_right) (le_sup_of_le_left (inf_le_inf_right _ (inf_le (mem_univ ()))))
  rw [word, word, RankRealization.CorrespondingSubmodules.rel_eq_of_mem_graphClosure hN
      (compare_high_inf_K_sup_base ρ ρ' b _ k) ((compare_high_inf_K_sup_base ρ ρ' b a k₀).sup
      (compare_high_inf_K_sup_base ρ ρ' b a k₁)),
    ENNReal.coe_one, one_mul]
end cmFieldPropertiesProof

def tagShiftOrderHom (C : Type) (c : ℝ) : Tag C →o Tag C := ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem neg_up_eq_up_neg {C : Type} (c : ℝ) (t : Tag C) : (t.up c).neg2 = t.neg2.up (-c) := Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : TaggedMatrixRank C R} (h : r.IsEigen) (ρ : RankRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem pull_shift_both_N (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (tagShiftOrderHom C c) (tagShiftOrderHom R c)).N b a m = 1 * r.N b a m := by
  refine NNReal.eq ?_
  change (r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m : ℝ) = _
  rw [h.col, h.row, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]

theorem rel_high_shift (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) = .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low_eq_ofReal, ρ.rel_high_low_eq_ofReal, ← ENNReal.ofReal_mul (Real.exp_pos c).le]
  exact congrArg _ (h.col _ _ _ _)

theorem rel_low_shift (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) = .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low_eq_ofReal, ρ.rel_high_low_eq_ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row _ _ _ _)

end AuxiliaryTheory.PlanarValuation.LatticeInterpolation
