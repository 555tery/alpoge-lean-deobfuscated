/- Reading edition
Defines graded pieces of a subobject cut out by two opposite filtrations and their
supremum, then proves monotonicity, rank preservation, top and bottom values,
compatibility with maps, comaps and direct sums.
-/

module

public import P.Auxiliary.G.GradedProjectorsForOppositeFiltrations

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.OppositeSplitting
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def gradedPiece (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ productSub fun _ => z.step m) ⊔ productSub fun _ => z.step (m + 1)) ⊓ productSub fun _ => z'.step (-m)
def inducedMap (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, gradedPiece z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toSubmoduleModel.endomorphismAlgebra}

theorem split_monotone : Monotone (inducedMap z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem gradedPiece_le_split (m : ℤ) (S : M.Sub ι) : gradedPiece z z' m S ≤ inducedMap z z' S := le_iSup (fun m => gradedPiece z z' m S) m

theorem constPow_unit_eq (U : M.Sub Unit) : (productSub fun _ : Unit => U) = U :=
  Sub.ext fun x => (mem_sigmaTensor_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem mul_apply_of_eq {f g k : M.toSubmoduleModel.endomorphismAlgebra} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w

theorem diffProj_apply (m : ℤ) (w : M.W) : (leadingCoefficientSpace e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace SplitData
variable (c : SplitData z z' R e)
include c

theorem mem_step_iff_fixed {m : ℤ} {x : ι → M.W} : x ∈ (productSub fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [mem_sigmaTensor_iff, ← c.commutant_bound_of_pow_sub, mem_endoMap_top_iff_fixed (c.idem m), forall_const]

theorem mem_step_succ_iff_fixed {m : ℤ} {x : ι → M.W} :
    x ∈ (productSub fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  rw [← c.mem_step_iff_fixed, Int.cast_add, Int.cast_one]

theorem mem_dual_step_iff_kernel {m : ℤ} {x : ι → M.W} : x ∈ (productSub fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [mem_sigmaTensor_iff, ← c.range_one_sub_projector_succ, mem_endoMap_top_iff_fixed
      (c.one_sub_projector_idempotent _), forall_const]
  exact forall_congr' fun i => sub_eq_self

omit [Fintype ι] in
theorem sum_diffProj_eq_self (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (leadingCoefficientSpace e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.sum_gradedProjector_eq_one) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

theorem gradedPiece_eq_image (m : ℤ) (S : M.Sub ι) : gradedPiece z z' m S = (S ⊓ productSub fun _ =>
    z.step m).mapEnd (leadingCoefficientSpace e m) := by
  refine le_antisymm ?_ (endoMap_le_iff.2 fun s hs => ⟨mem_sup2.2 ⟨s, hs, fun i => -(e (m + 1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup2.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.mem_dual_step_iff_kernel.1 hx' i
    rw [Pi.add_apply, map_add, c.mem_step_succ_iff_fixed.1 ht i] at this
    change (leadingCoefficientSpace e m).1 (s i) = s i + t i
    rw [diffProj_apply, c.mem_step_iff_fixed.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.mem_step_succ_iff_fixed.2 fun i => by rw [map_neg, mul_apply_of_eq (c.idem _)]
  · funext i
    rw [Pi.add_apply, diffProj_apply, c.mem_step_iff_fixed.1 hs.2 i, sub_eq_add_neg]
  · exact c.mem_dual_step_iff_kernel.2 fun i => mul_apply_of_eq (c.projector_mul_graded_of_gt (by omega)) _

theorem mem_gradedPiece_iff {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (gradedPiece z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (leadingCoefficientSpace e m).1 (s i)) = x := by
  rw [c.gradedPiece_eq_image, mem_mapEnd]
  simp only [mem_inf2, c.mem_step_iff_fixed, and_assoc]

theorem mem_split_iff {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (inducedMap z z' S).1 ↔ ∀ m, (fun i => (leadingCoefficientSpace e m).1 (x i)) ∈ (gradedPiece z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le : inducedMap z z' S ≤ (gradedPiece z z' m S).comapEnd (leadingCoefficientSpace e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.mem_gradedPiece_iff.1 hy
      rw [mem_comapEnd]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [mul_apply_of_eq (c.gradedProjector_idempotent m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => mul_apply_of_eq (c.gradedProjector_mul_eq_zero hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.sum_diffProj_eq_self x]
    exact Submodule.sum_mem _ fun m _ => gradedPiece_le_split m S (hx m)

theorem gradedPiece_split_eq (m : ℤ) (S : M.Sub ι) : gradedPiece z z' m (inducedMap z z' S) = gradedPiece z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.mem_gradedPiece_iff.1 hx
    exact c.mem_split_iff.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.mem_gradedPiece_iff.1 hx
    exact c.mem_gradedPiece_iff.2 ⟨_, gradedPiece_le_split m S hx, fun i => mul_apply_of_eq (c.projector_mul_graded_of_le le_rfl) _,
      funext fun i => mul_apply_of_eq (c.gradedProjector_idempotent m) _⟩

theorem rank_inf_step_eq_add (m : ℤ) (S : M.Sub ι) : FiniteRankModel.size2 (M := M) (S ⊓ productSub fun _ => z.step m) =
    FiniteRankModel.size2 (gradedPiece z z' m S) + FiniteRankModel.size2 (M := M) (S ⊓ productSub fun _ => z.step (m + 1 : ℤ)) := by
  rw [FiniteRankModel.dim_eq_endo_add_ker (leadingCoefficientSpace e m), c.gradedPiece_eq_image]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [mem_inf2, mem_comapEnd, mem_bot2, c.mem_step_iff_fixed, funext_iff, Pi.zero_apply, diffProj_apply, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix : ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, mul_apply_of_eq (c.projector_mul_of_le (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩

theorem rank_split_inf_step_eq (m : ℤ) (S : M.Sub ι) :
    FiniteRankModel.size2 (M := M) (inducedMap z z' S ⊓ productSub fun _ => z.step m) = FiniteRankModel.size2 (M :=
        M) (S ⊓ productSub fun _ => z.step m) := by
  have high : ∀ l : ℤ, R < l →
      FiniteRankModel.size2 (M := M) (inducedMap z z' S ⊓ productSub fun _ => z.step l) = FiniteRankModel.size2 (M :=
          M) (S ⊓ productSub fun _ => z.step l) :=
    fun l hl => by rw [step_eq_bot_of_radius_lt c.int hl, sigmaTensor_bot, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R + 1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.rank_inf_step_eq_add, c.rank_inf_step_eq_add (m - 1) S, c.gradedPiece_split_eq, sub_add_cancel, ih]
  · exact high m (by omega)

theorem rank_split_eq (S : M.Sub ι) : FiniteRankModel.size2 (inducedMap z z' S) = FiniteRankModel.size2 S := by
  have := c.rank_split_inf_step_eq (-R) S
  rwa [step_eq_top_of_le_neg_radius c.int le_rfl, sigmaTensor_top, inf_top_eq, inf_top_eq] at this

theorem split_top : inducedMap z z' (⊤ : M.Sub ι) = ⊤ := FiniteRankModel.eq_of_le_of_dim_le le_top (c.rank_split_eq ⊤).ge

theorem split_bot : inducedMap z z' (⊥ : M.Sub ι) = ⊥ := (FiniteRankModel.eq_of_le_of_dim_le bot_le (c.rank_split_eq ⊥).le).symm

theorem map_split_le (t : Matrix κ ι K) (A : M.Sub ι) : (inducedMap z z' A).map t ≤ inducedMap z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.mem_split_iff.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.mem_gradedPiece_iff.1 (c.mem_split_iff.1 hx m)
  refine c.mem_gradedPiece_iff.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (arithmetic_action_map_end (e m).1 t s) k, funext fix]
  · rw [← arithmetic_action_map_end, ← arithmetic_action_map_end, eq]

theorem split_comap_le (t : Matrix κ ι K) (B : M.Sub κ) : inducedMap z z' (B.comap2 t) ≤ (inducedMap z z' B).comap2 t :=
  map_le_iff_le_comap2.1 ((c.map_split_le t _).trans (split_monotone (map_le_iff_le_comap2.2 le_rfl)))

theorem gradedPiece_sum (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    gradedPiece z z' m (A.blockSum B) = (gradedPiece z z' m A).blockSum (gradedPiece z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [mem_prod2, c.mem_gradedPiece_iff]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩

theorem split_sum (A : M.Sub ι) (B : M.Sub κ) : inducedMap z z' (A.blockSum B) = (inducedMap z z' A).blockSum (inducedMap z z' B) :=
  Sub.ext fun x => by simp only [mem_prod2, c.mem_split_iff, c.gradedPiece_sum, forall_and]

theorem split_compatible (S : M.Sub Unit) : Filtration2.IsCellSplit z z' (inducedMap z z' S) :=
  (c.isCellSplit_iff _).2 fun m => endoMap_le_iff.2 fun _ hx => gradedPiece_le_split m S (c.mem_split_iff.1 hx m)

theorem split_eq_self_of_compatible {S : M.Sub Unit} (h : Filtration2.IsCellSplit z z' S) : inducedMap z z' S = S := by
  refine FiniteRankModel.eq_of_le_of_dim_le (iSup_le fun m => ?_) (c.rank_split_eq S).ge
  rw [c.gradedPiece_eq_image]
  exact (map_end_mono _ inf_le_left).trans ((c.isCellSplit_iff S).1 h m)

theorem rank_split_inf_real_step (S : M.Sub Unit) (b : ℝ) :
    FiniteRankModel.size2 (M := M) (inducedMap z z' S ⊓ z.step b) = FiniteRankModel.size2 (M := M) (S ⊓ z.step b) := by
  simpa only [constPow_unit_eq, ← c.int.1 b] using c.rank_split_inf_step_eq ⌈b⌉ S
end SplitData

end LocalModels.OppositeSplitting
end AuxiliaryTheory
