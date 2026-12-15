/- Reading edition
Constructs mutually orthogonal projections for two bounded opposite filtrations and
characterizes membership in their integer steps by the vanishing of complementary
projections.
-/

module

public import P.Auxiliary.S.ShiftedJetsAndLocalPairings
public import P.Auxiliary.U.UnitIndexedSubobjectsAsSubmodules

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.OppositePair
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def intStep (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem intStep_antitone (z : M.F) : Antitone (intStep z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem step_eq_intStep (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = intStep z m := by rw [h, intStep]

theorem intStep_eq_top_of_le_neg {z : M.F} {R : ℕ} (h : IsIntegerStep z R) {m : ℤ} (hm : m ≤ -R) : intStep z m = ⊤ :=
  top_le_iff.1 (h.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem intStep_eq_bot_of_lt {z : M.F} {R : ℕ} (h : IsIntegerStep z R) {m : ℤ} (hm : (R : ℤ) < m) : intStep z m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans h.2.2.le)

variable (c : CellDecomposition M)

def swap : CellDecomposition M := ⟨c.z', c.z, c.R, (box_comm _ _).trans c.of_equiv2, c.boundedBy_dual⟩

def gradedProjector (m : ℤ) : M.toSubmoduleModel.endomorphismAlgebra := c.exists_idempotent_of_opposite.choose m

def prob (m : ℤ) : M.W →ₗ[K] M.W := (gradedProjector c m).1

theorem gradedProjector_apply (m : ℤ) (w : M.W) : (gradedProjector c m).1 w = prob c m w := rfl

theorem projection_idempotent (m : ℤ) (w : M.W) : prob c m (prob c m w) = prob c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_idempotent_of_opposite.choose_spec.1 m)) w

theorem projection_orthogonal {l m : ℤ} (h : l ≠ m) (w : M.W) : prob c l (prob c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_idempotent_of_opposite.choose_spec.2.1 l m h)) w

theorem sum_projections_eq_self (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, prob c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.exists_idempotent_of_opposite.choose_spec.2.2.1) w
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  exact h

private theorem projection_mem_intersection (m : ℤ) (w : M.W) : prob c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).toSubmodule2 := by
  rw [← c.exists_idempotent_of_opposite.choose_spec.2.2.2.1 m]
  exact mem_pushforward_toSubmodule.2 ⟨w, mem_top_toSubmodule w, rfl⟩

theorem projection_mem_intStep (m : ℤ) (w : M.W) : prob c m w ∈ (intStep c.z m).toSubmodule2 := (projection_mem_intersection c m w).1

theorem projection_mem_opposite_intStep (m : ℤ) (w : M.W) : prob c m w ∈ (intStep c.z' (-m)).toSubmodule2 := by
  rw [← step_eq_intStep _ (Int.cast_neg m).symm]
  exact (projection_mem_intersection c m w).2

private theorem range_le_ker_of_ne {l m : ℤ} (h : l ≠ m) :
    Sub.mapEnd (c.exists_idempotent_of_opposite.choose m) (⊤ : M.Sub Unit) ≤ Sub.comapEnd (gradedProjector c l) ⊥ :=
        le_of_toSubmodule_le fun _ hw => by
  obtain ⟨v, -, rfl⟩ := mem_pushforward_toSubmodule.1 hw
  exact mem_pullback_toSubmodule.2 (mem_bot_toSubmodule_iff.2 (projection_orthogonal c h v))

variable {c} {m : ℤ} {w : M.W}

theorem mem_intStep_iff_projections_below : w ∈ (intStep c.z m).toSubmodule2 ↔ ∀ l < m, prob c l w = 0 := by
  constructor
  · intro hw l hl
    have : intStep c.z m ≤ Sub.comapEnd (gradedProjector c l) ⊥ :=
      (c.exists_idempotent_of_opposite.choose_spec.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => range_le_ker_of_ne c (hl.trans_le hi).ne)
    exact mem_bot_toSubmodule_iff.1 (mem_pullback_toSubmodule.1 (toSubmodule_mono this hw))
  · intro h
    rw [← sum_projections_eq_self c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge l m).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact toSubmodule_mono (intStep_antitone _ hl) (projection_mem_intStep c l w)

theorem mem_opposite_iff_projections_above : w ∈ (intStep c.z' (-m)).toSubmodule2 ↔ ∀ l > m, prob c l w = 0 := by
  constructor
  · intro hw l hl
    have : intStep c.z' (-m) ≤ Sub.comapEnd (gradedProjector c l) ⊥ :=
      (step_eq_intStep _ (Int.cast_neg m).symm).symm.trans_le <|
        (c.exists_idempotent_of_opposite.choose_spec.2.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi =>
            range_le_ker_of_ne c (hi.trans_lt hl).ne')
    exact mem_bot_toSubmodule_iff.1 (mem_pullback_toSubmodule.1 (toSubmodule_mono this hw))
  · intro h
    rw [← sum_projections_eq_self c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge m l).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact toSubmodule_mono (intStep_antitone _ (neg_le_neg hl)) (projection_mem_opposite_intStep c l w)

theorem eq_of_projections_eq {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → prob c l w = prob c l w') : w = w' := by
  rw [← sum_projections_eq_self c w, ← sum_projections_eq_self c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2

theorem projection_zero_above_bound (h : (c.R : ℤ) < m) (w : M.W) : prob c m w = 0 := by
  simpa only [intStep_eq_bot_of_lt c.int h, mem_bot_toSubmodule_iff] using projection_mem_intStep c m w

theorem projection_zero_below_bound (h : m < -(c.R : ℤ)) (w : M.W) : prob c m w = 0 := by
  simpa only [intStep_eq_bot_of_lt c.boundedBy_dual (lt_neg_of_lt_neg h),
      mem_bot_toSubmodule_iff] using projection_mem_opposite_intStep c m w

theorem eq_zero_of_mem_separated_steps (h : w ∈ (intStep c.z (m + 1)).toSubmodule2) (h' : w ∈ (intStep c.z' (-m)).toSubmodule2) : w = 0 :=
  eq_of_projections_eq fun l _ _ => by
    rw [map_zero]
    exact (lt_or_ge m l).elim (mem_opposite_iff_projections_above.1 h' l) fun hl => mem_intStep_iff_projections_below.1 h l (by omega)

theorem sub_projection_mem_next_step (h : w ∈ (intStep c.z m).toSubmodule2) : w - prob c m w ∈ (intStep c.z (m + 1)).toSubmodule2 :=
  mem_intStep_iff_projections_below.2 fun l hl => by
    rcases eq_or_ne l m with rfl | hNonzero
    · rw [map_sub, projection_idempotent, sub_self]
    · rw [map_sub, projection_orthogonal c hNonzero, mem_intStep_iff_projections_below.1 h l (by omega), sub_self]

theorem sub_projection_mem_opposite_next (h : w ∈ (intStep c.z' (-m)).toSubmodule2) : w - prob c m w ∈
    (intStep c.z' (-(m - 1))).toSubmodule2 :=
  mem_opposite_iff_projections_above.2 fun l hl => by
    rcases eq_or_ne l m with rfl | hNonzero
    · rw [map_sub, projection_idempotent, sub_self]
    · rw [map_sub, projection_orthogonal c hNonzero, mem_opposite_iff_projections_above.1 h l (by omega), sub_self]

theorem projection_eq_self_of_mem_both (h : w ∈ (intStep c.z m).toSubmodule2) (h' : w ∈ (intStep c.z'
    (-m)).toSubmodule2) : prob c m w = w :=
  (sub_eq_zero.1 (eq_zero_of_mem_separated_steps (sub_projection_mem_next_step h) (Submodule.sub_mem _ h'
      (projection_mem_opposite_intStep c m w)))).symm

theorem compatibility_swap_iff {S : M.Sub Unit} : Filtration2.IsCellSplit (swap c).z (swap c).z' S ↔
    Filtration2.IsCellSplit c.z c.z' S := by
  rw [Filtration2.IsCellSplit, Filtration2.IsCellSplit, add_comm]; rfl

theorem gradedSubobject_eq_iSup (c : CellDecomposition M) (S : M.Sub Unit) :
    c.cellClosure Unit S = ⨆ m : ℤ, ((S ⊓ intStep c.z m) ⊔ intStep c.z (m + 1)) ⊓ intStep c.z' (-m) := by
  have one : ∀ U : M.Sub Unit, (productSub fun _ : Unit => U) = U := fun U =>
    Sub.ext fun x => (mem_sigmaTensor_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩
  simp only [CellDecomposition.cellClosure, one, intStep, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem projection_mem_gradedSubobject {S : M.Sub Unit} (h : w ∈ S.toSubmodule2) (h' : w ∈ (intStep c.z m).toSubmodule2) :
    prob c m w ∈ (c.cellClosure Unit S).toSubmodule2 := by
  rw [gradedSubobject_eq_iSup]
  refine toSubmodule_mono (le_iSup (fun m => ((S ⊓ intStep c.z m) ⊔ intStep c.z (m + 1)) ⊓ intStep c.z' (-m)) m)
    (mem_inf_toSubmodule.2 ⟨mem_sup_toSubmodule_iff_sub.2 ⟨w, mem_inf_toSubmodule.2 ⟨h, h'⟩, ?_⟩, projection_mem_opposite_intStep c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (sub_projection_mem_next_step h')

end LocalModels.OppositePair
end AuxiliaryTheory
