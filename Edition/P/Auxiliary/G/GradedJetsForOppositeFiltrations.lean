/- Reading edition
Characterizes leading coefficients of constrained jets and identifies the graded jet space
with the graded subobject of a leading image for the swapped opposite pair.
-/

module

public import P.Auxiliary.L.LeadingSubspacesForOppositePairs

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.OppositePair
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : SaturatedFamily M}

theorem mem_leadingCoefficientSpace {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.leadingCoefficientSpace g z R j).toSubmodule2 ↔ ∃ x ∈ (𝔟.jets g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (intStep z (R - i + if i < j then 1 else 0)).toSubmodule2) ∧
        w - x j ∈ (intStep z (R - j + 1)).toSubmodule2 := by
  have e : ∀ i : Fin (2 * R + 1), z.step (R - i + if (i : ℕ) < j then 1 else 0) =
      intStep z (R - i + if i < j then 1 else 0) := fun i => step_eq_intStep z (by simp [apply_ite (Int.cast (R := ℝ))])
  rw [SaturatedFamily.leadingCoefficientSpace, step_eq_intStep z (m := R - j + 1) (by simp), mem_sup_toSubmodule_iff_sub]
  simp only [e, mem_map_toSubmodule, coordinate_action_eq_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx.1, (mem_sigmaTensor_iff _ x).1 hx.2, h⟩
  · rintro ⟨x, hx, hx', h⟩
    exact ⟨_, ⟨x, ⟨hx, (mem_sigmaTensor_iff _ x).2 hx'⟩, rfl⟩, h⟩

theorem intStep_succ_le_leadingCoeffSpace (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    intStep z (R - j + 1) ≤ 𝔟.leadingCoefficientSpace g z R j := (step_eq_intStep z (by simp)).ge.trans le_sup_right

theorem leadingCoeffSpace_le_intStep (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.leadingCoefficientSpace g z R j ≤ intStep z (R - j) := le_of_toSubmodule_le fun w hw => by
  obtain ⟨x, -, hx, h⟩ := mem_leadingCoefficientSpace.1 hw
  rw [← sub_add_cancel w (x j)]
  exact Submodule.add_mem _ (toSubmodule_mono (intStep_antitone z (by omega)) h) (by simpa using hx j)

theorem gradedJetSpace_eq_iSup_intStep (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M) :
    𝔟.gradedJetSpace g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.leadingCoefficientSpace g c.z c.R j ⊓ intStep c.z' (-(c.R - j)) :=
  iSup_congr fun j => by rw [step_eq_intStep c.z' (m := -(c.R - j)) (by simp)]

variable {c : CellDecomposition M}

theorem mem_jetLead {w : M.W} : w ∈ (stableLead 𝔟 g c).toSubmodule2 ↔ ∃ x ∈ (𝔟.jets g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (intStep c.z (c.R - i)).toSubmodule2) ∧ sumGradedProjections c _ c.R x = w :=
  (mem_lead_iff (filtered_window_le_window _ _)).trans
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, mem_coefficient_window_iff.1 hx.2, e⟩, fun ⟨x, hx, hx', e⟩ => ⟨x, ⟨hx,
        mem_coefficient_window_iff.2 hx'⟩, e⟩⟩

private theorem leadingCoeff_inf_le_graded_jetLead (j : Fin (2 * c.R + 1)) :
    𝔟.leadingCoefficientSpace g c.z c.R j ⊓ intStep c.z' (-(c.R - j)) ≤ (swap c).cellClosure Unit (stableLead 𝔟 g c) := by
  rw [gradedSubobject_eq_iSup]
  refine le_iSup_of_le (-(c.R - j)) (le_of_toSubmodule_le fun w hw => ?_)
  have hw₀ : w ∈ (intStep c.z (c.R - j)).toSubmodule2 := toSubmodule_mono (leadingCoeffSpace_le_intStep 𝔟 g c.z j) hw.1
  obtain ⟨x, hx, hx', h⟩ := mem_leadingCoefficientSpace.1 hw.1
  have ht : sumGradedProjections c _ c.R x ∈ (intStep c.z' (-(c.R - j))).toSubmodule2 :=
      mem_opposite_iff_projections_above.2 fun l hl => by
    rcases lt_or_ge (c.R : ℤ) l with hR | hR
    · exact projection_zero_above_bound hR _
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * c.R + 1), l = c.R - i := ⟨⟨(c.R - l).toNat, by omega⟩, by simp; omega⟩
      rw [proj_sum_graded_projections]
      exact mem_intStep_iff_projections_below.1 (hx' i) _ (by rw [ite_eq_left (by omega)]; omega)
  have e : prob c (c.R - j) (sumGradedProjections c _ c.R x) = w := by
    rw [proj_sum_graded_projections, ← projection_eq_self_of_mem_both hw₀ hw.2, eq_comm, ← sub_eq_zero, ← map_sub]
    exact mem_intStep_iff_projections_below.1 h _ (by omega)
  refine mem_inf_toSubmodule.2 ⟨mem_sup_toSubmodule_iff_sub.2 ⟨_, mem_inf_toSubmodule.2 ⟨mem_jetLead.2 ⟨x, hx,
      fun i => ?_, rfl⟩, ht⟩, ?_⟩, ?_⟩
  · exact toSubmodule_mono (intStep_antitone _ (by split_ifs <;> omega)) (hx' i)
  · rw [← e, sub_mem_comm_iff, show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
    exact sub_projection_mem_opposite_next ht
  · rwa [neg_neg]

private theorem graded_jetLead_le_gradedJetSpace : (swap c).cellClosure Unit (stableLead 𝔟 g c) ≤ 𝔟.gradedJetSpace g c := by
  rw [gradedSubobject_eq_iSup, gradedJetSpace_eq_iSup_intStep]
  refine iSup_le fun m => le_of_toSubmodule_le fun w hw => ?_
  obtain ⟨m, rfl⟩ := neg_surjective m
  obtain ⟨t, ht, h⟩ := mem_sup_toSubmodule_iff_sub.1 hw.1
  have hw₀ : w ∈ (intStep c.z m).toSubmodule2 := neg_neg m ▸ hw.2
  have ht₀ : t ∈ (intStep c.z' (-m)).toSubmodule2 := ht.2
  replace h : w - t ∈ (intStep c.z' (-(m - 1))).toSubmodule2 := by rwa [neg_sub, sub_eq_neg_add]
  have hw₁ : w ∈ (intStep c.z' (-m)).toSubmodule2 := by
    rw [← sub_add_cancel w t]
    exact Submodule.add_mem _ (toSubmodule_mono (intStep_antitone _ (by omega)) h) ht₀
  by_cases hm : m < -c.R ∨ c.R < m
  · rw [← projection_eq_self_of_mem_both hw₀ hw₁, hm.elim (projection_zero_below_bound · w) (projection_zero_above_bound · w)]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * c.R + 1), m = c.R - j := ⟨⟨(c.R - m).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨x, hx, hx', rfl⟩ := mem_jetLead.1 ht.1
  refine toSubmodule_mono (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.leadingCoefficientSpace g c.z c.R j ⊓ intStep c.z' (-(c.R - j))) j)
    (mem_inf_toSubmodule.2 ⟨mem_leadingCoefficientSpace.2 ⟨x, hx, fun i => ?_, ?_⟩, hw₁⟩)
  · split_ifs with hi
    · have := sub_projection_mem_next_step (hx' i)
      rwa [← proj_sum_graded_projections, mem_opposite_iff_projections_above.1 ht₀ _ (by omega), sub_zero] at this
    · simpa using hx' i
  · have e : prob c (c.R - j) (x j) = w := by
      rw [← proj_sum_graded_projections, ← projection_eq_self_of_mem_both hw₀ hw₁, eq_comm, ← sub_eq_zero, ← map_sub]
      exact mem_opposite_iff_projections_above.1 h _ (by omega)
    rw [← e, sub_mem_comm_iff]
    exact sub_projection_mem_next_step (hx' j)

theorem gradedJetSpace_eq_graded_jetLead (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M) :
    𝔟.gradedJetSpace g c = (swap c).cellClosure Unit (stableLead 𝔟 g c) :=
  le_antisymm ((gradedJetSpace_eq_iSup_intStep 𝔟 g c).trans_le (iSup_le leadingCoeff_inf_le_graded_jetLead))
      graded_jetLead_le_gradedJetSpace

theorem dim_gradedJetSpace (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : CellDecomposition M) :
    FiniteRankModel.size2 (𝔟.gradedJetSpace g c) = 𝔟.growthRate := by
  rw [gradedJetSpace_eq_graded_jetLead, CellDecomposition.dim_cellClosure, dimension_stable_lead 𝔟 hg]

theorem gradedJetSpace_cancels (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M) :
    Filtration2.IsCellSplit c.z c.z' (𝔟.gradedJetSpace g c) := by
  rw [gradedJetSpace_eq_graded_jetLead]
  exact compatibility_swap_iff.1 ((swap c).isCellSplit_cellClosure _)

theorem gradedJetSpace_slice_eq_leading (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c :
    CellDecomposition M) (j : Fin (2 * c.R + 1)) :
    (𝔟.gradedJetSpace g c ⊓ intStep c.z (c.R - j)) ⊔ intStep c.z (c.R - j + 1) = 𝔟.leadingCoefficientSpace g c.z c.R j := by
  have part : 𝔟.gradedJetSpace g c ≤ (𝔟.leadingCoefficientSpace g c.z c.R j).comapEnd (gradedProjector c (c.R - j)) := by
    rw [gradedJetSpace_eq_iSup_intStep]
    refine iSup_le fun i => le_of_toSubmodule_le fun w hw => mem_pullback_toSubmodule.2 ?_
    rw [gradedProjector_apply, ← projection_eq_self_of_mem_both (toSubmodule_mono (leadingCoeffSpace_le_intStep 𝔟 g c.z i) hw.1) hw.2]
    rcases eq_or_ne j i with rfl | h
    · rw [projection_idempotent, projection_eq_self_of_mem_both (toSubmodule_mono (leadingCoeffSpace_le_intStep 𝔟 g c.z j) hw.1) hw.2]
      exact hw.1
    · rw [projection_orthogonal c (by omega)]
      exact Submodule.zero_mem _
  refine le_antisymm (sup_le (le_of_toSubmodule_le fun w hw => ?_) (intStep_succ_le_leadingCoeffSpace 𝔟 g c.z c.R j))
      (le_of_toSubmodule_le fun w hw => ?_)
  · rw [← sub_add_cancel w (prob c (c.R - j) w)]
    exact Submodule.add_mem _ (toSubmodule_mono (intStep_succ_le_leadingCoeffSpace 𝔟 g c.z c.R j)
        (sub_projection_mem_next_step hw.2)) (toSubmodule_mono part hw.1)
  · have h := sub_projection_mem_next_step (toSubmodule_mono (leadingCoeffSpace_le_intStep 𝔟 g c.z j) hw)
    refine mem_sup_toSubmodule_iff_sub.2 ⟨_, mem_inf_toSubmodule.2 ⟨?_, projection_mem_intStep c _ w⟩, h⟩
    rw [gradedJetSpace_eq_iSup_intStep]
    refine toSubmodule_mono (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.leadingCoefficientSpace g c.z c.R j ⊓ intStep c.z' (-(c.R - j))) j)
      (mem_inf_toSubmodule.2 ⟨?_, projection_mem_opposite_intStep c _ w⟩)
    rw [← sub_sub_cancel w (prob c (c.R - j) w)]
    exact Submodule.sub_mem _ hw (toSubmodule_mono (intStep_succ_le_leadingCoeffSpace 𝔟 g c.z c.R j) h)

end LocalModels.OppositePair
end AuxiliaryTheory
