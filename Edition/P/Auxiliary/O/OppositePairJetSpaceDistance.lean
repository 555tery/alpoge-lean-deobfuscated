/- Reading edition
Bounds the distance between graded jet spaces by four times the dimension of a
complementary summand outside which the filtration pairs agree.
-/

module

public import P.Auxiliary.G.GradedJetsForOppositeFiltrations
public import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.OppositePair
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def MapsIntegerSteps (p : M.W →ₗ[K] M.W) (c c' : CellDecomposition M) : Prop :=
  (∀ m, ∀ w ∈ (intStep c.z m).toSubmodule2, p w ∈ (intStep c'.z m).toSubmodule2) ∧
      ∀ m, ∀ w ∈ (intStep c.z' m).toSubmodule2, p w ∈ (intStep c'.z' m).toSubmodule2

theorem MapsIntegerSteps.swap {p : M.W →ₗ[K] M.W} {c c' : CellDecomposition M} (h : MapsIntegerSteps p c c') :
    MapsIntegerSteps p (swap c) (swap c') := h.symm

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.toSubmodule2 ↔ p w = 0) (combined_hypotheses : ∀ w,
    w - p w ∈ B.toSubmodule2)
  {c c' : CellDecomposition M} (h : MapsIntegerSteps p c c') (h' : MapsIntegerSteps p c' c')

include ker h' in
private theorem graded_subobject_complement_eq_self : c'.cellClosure Unit B = B := by
  refine FiniteRankModel.eq_of_le_of_dim_le ?_ (c'.dim_cellClosure _ B).ge
  rw [gradedSubobject_eq_iSup]
  refine iSup_le fun m => le_of_toSubmodule_le fun w hw => (ker w).2 (eq_zero_of_mem_separated_steps (m := m) ?_ (h'.2 _ w hw.2))
  obtain ⟨b, hb, ht⟩ := mem_sup_toSubmodule_iff_sub.1 hw.1
  simpa only [map_sub, (ker b).1 hb.1, sub_zero] using h'.1 _ _ ht

include ker combined_hypotheses h h' in
private theorem graded_subobject_le_of_contains {V : M.Sub Unit} (hV : B ≤ V) : c.cellClosure Unit V ≤ c'.cellClosure Unit V := by
  rw [gradedSubobject_eq_iSup c]
  refine iSup_le fun m => le_of_toSubmodule_le fun w hw => ?_
  obtain ⟨v, hV2, ht⟩ := mem_sup_toSubmodule_iff_sub.1 hw.1
  rw [← sub_add_cancel w (p w)]
  refine Submodule.add_mem _ (toSubmodule_mono ((graded_subobject_complement_eq_self ker h').ge.trans
      (c'.cellClosure_mono _ hV)) (combined_hypotheses w)) ?_
  rw [gradedSubobject_eq_iSup]
  refine toSubmodule_mono (le_iSup (fun m => ((V ⊓ intStep c'.z m) ⊔ intStep c'.z (m + 1)) ⊓ intStep c'.z' (-m)) m) (mem_inf_toSubmodule.2
    ⟨mem_sup_toSubmodule_iff_sub.2 ⟨p v, mem_inf_toSubmodule.2 ⟨?_, h.1 _ v hV2.2⟩, map_sub p w v ▸ h.1 _ _ ht⟩, h.2 _ w hw.2⟩)
  rw [← sub_sub_cancel v (p v)]
  exact Submodule.sub_mem _ hV2.1 (toSubmodule_mono hV (combined_hypotheses v))

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem lead_le_sup_complement {E : M.Sub (Fin n)} (hE : E ≤ joinShiftedUnit (intStep c.z) n N) (hRenamed :
    E ≤ joinShiftedUnit (intStep c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := le_of_toSubmodule_le fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (mem_lead_iff hE).1 hw
  refine mem_sup_toSubmodule_iff_sub.2 ⟨_, (mem_lead_iff hRenamed).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [sumGradedProjections, sumGradedProjections, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => (ker _).2 (eq_zero_of_mem_separated_steps (c := c') (m := N - i) ?_ ?_)
  · rw [← sub_sub_sub_cancel_left _ _ (x i), map_sub]
    exact Submodule.sub_mem _ (h'.1 _ _ (sub_projection_mem_next_step (mem_coefficient_window_iff.1 (hRenamed hx) i)))
      (h.1 _ _ (sub_projection_mem_next_step (mem_coefficient_window_iff.1 (hE hx) i)))
  · rw [map_sub]
    exact Submodule.sub_mem _ (h.2 _ _ (projection_mem_opposite_intStep c _ _)) (h'.2 _ _ (projection_mem_opposite_intStep c' _ _))

include combined_hypotheses h in
private theorem step_intersection_dim_drop_le (m : ℤ) :
    FiniteRankModel.size2 (M := M) (intStep c.z (m + 1) ⊓ intStep c'.z m) - FiniteRankModel.size2 (M :=
        M) (intStep c.z (m + 1) ⊓ intStep c'.z (m + 1)) ≤
      FiniteRankModel.size2 (M := M) (intStep c'.z m ⊓ B) - FiniteRankModel.size2 (M := M) (intStep c'.z (m + 1) ⊓ B) := by
  have anti : intStep c'.z (m + 1) ≤ intStep c'.z m := intStep_antitone _ (by omega)
  have h₁ : intStep c.z (m + 1) ⊓ intStep c'.z m ≤ intStep c.z (m + 1) ⊓ (intStep c'.z (m + 1) ⊔ intStep c'.z m ⊓ B) :=
    le_inf inf_le_left (le_of_toSubmodule_le fun w hw => mem_sup_toSubmodule_iff_sub.2 ⟨p w, h.1 _ w hw.1,
      mem_inf_toSubmodule.2 ⟨Submodule.sub_mem _ hw.2 (toSubmodule_mono anti (h.1 _ w hw.1)), combined_hypotheses w⟩⟩)
  have h₂ := ValuedLattice.val_inf_sub_le_of_le (L := M.Sub Unit) (intStep c.z (m + 1))
    (le_sup_left : intStep c'.z (m + 1) ≤ intStep c'.z (m + 1) ⊔ intStep c'.z m ⊓ B)
  have h₃ := FiniteRankModel.dim_sup_add_dim_inf (intStep c'.z (m + 1)) (intStep c'.z m ⊓ B)
  rw [← inf_assoc, inf_eq_left.2 anti] at h₃
  simp only [FiniteRankModel.val_eq_dim] at h₂
  linarith [FiniteRankModel.dim_mono h₁]

include combined_hypotheses h in
private theorem window_intersection_dim_drop_le : FiniteRankModel.size2 (M := M) (joinShiftedUnit (fun m =>
    intStep c.z m ⊓ intStep c'.z m) n N ⊓ joinShiftedUnit (intStep c.z) n (N + 1)) -
    FiniteRankModel.size2 (joinShiftedUnit (fun m => intStep c.z m ⊓ intStep c'.z m) n (N + 1)) ≤ FiniteRankModel.size2 B := by
  let F : ℕ → ℝ := fun i => FiniteRankModel.size2 (M := M) (intStep c'.z (N + 1 - i) ⊓ B)
  have hSumDiffLe : ∑ i : Fin n, (F (i + 1) - F i) ≤ FiniteRankModel.size2 B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i), Finset.sum_range_sub]
    linarith [FiniteRankModel.dim_nonneg (M := M) (intStep c'.z (N + 1 - (0 : ℕ)) ⊓ B),
      FiniteRankModel.dim_mono (inf_le_right : intStep c'.z (N + 1 - n) ⊓ B ≤ B)]
  refine le_trans ?_ hSumDiffLe
  rw [joinShiftedUnit, joinShiftedUnit, joinShiftedUnit, sigmaTensor_inf, rank_sigmaTensor, rank_sigmaTensor, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have anti : intStep c.z (N - i + 1) ≤ intStep c.z (N - i) := intStep_antitone _ (by omega)
  simp only [F, Nat.cast_succ, add_sub_add_right_eq_sub]
  simp only [add_sub_right_comm]
  rw [inf_right_comm, inf_eq_right.2 anti]
  exact step_intersection_dim_drop_le combined_hypotheses h _

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M)

include hg combined_hypotheses h in
private theorem growth_sub_common_lead_dim_le (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.growthRate - FiniteRankModel.size2 (lead c (n + 1) N (filteredWindow 𝔟 (fun m =>
        intStep c.z m ⊓ intStep c'.z m) g (n + 1) N)) ≤ FiniteRankModel.size2 B := by
  have full := dim_filtered_window_difference 𝔟 (fun m => intStep c.z m ⊓ intStep c'.z m) hg (N := N) (n := n)
    (by rw [intStep_eq_bot_of_lt c.int (by omega), bot_inf_eq]) (by rw [intStep_eq_top_of_le_neg c.int h₁,
        intStep_eq_top_of_le_neg c'.int h₁', inf_idem])
  have le : joinShiftedUnit (fun m => intStep c.z m ⊓ intStep c'.z m) (n + 1) (N + 1) ≤
      joinShiftedUnit (fun m => intStep c.z m ⊓ intStep c'.z m) (n + 1) N ⊓ joinShiftedUnit (intStep c.z) (n + 1) (N + 1) :=
    le_inf (coefficient_window_succ_le ((intStep_antitone _).inf (intStep_antitone _)) _ _) (coefficient_window_mono fun _ => inf_le_left)
  have hSubBound := ValuedLattice.val_inf_sub_le_of_le (L := M.Sub (Fin (n + 1))) (𝔟.jets g (n + 1)) le
  rw [dimension_lead ((filtered_window_le_window _ _).trans (coefficient_window_mono fun _ => inf_le_left)), filteredWindow, inf_assoc]
  simp only [FiniteRankModel.val_eq_dim, filteredWindow] at hSubBound full
  linarith [window_intersection_dim_drop_le (n := n + 1) (N := N) combined_hypotheses h]

include hg ker combined_hypotheses h h' in
private theorem graded_jet_rel_le_twice_dim : ValuedLattice.rel (𝔟.gradedJetSpace g c) (𝔟.gradedJetSpace g c') ≤
    2 * FiniteRankModel.size2 B := by
  obtain ⟨N, n, h₀, h₀', h₁, h₁'⟩ : ∃ (N : ℤ) (n : ℕ), c.R ≤ N ∧ c'.R ≤ N ∧ N - n ≤ -c.R ∧ N - n ≤ -c'.R :=
    ⟨c.R + c'.R, 2 * (c.R + c'.R), by omega⟩
  set E := filteredWindow 𝔟 (fun m => intStep c.z m ⊓ intStep c'.z m) g (n + 1) N
  have hE : E ≤ filteredWindow 𝔟 (intStep c.z) g (n + 1) N := inf_le_inf_left _ (coefficient_window_mono fun _ => inf_le_left)
  have hRenamed : E ≤ filteredWindow 𝔟 (intStep c'.z) g (n + 1) N := inf_le_inf_left _ (coefficient_window_mono fun _ => inf_le_right)
  have hS : lead c (n + 1) N E ≤ stableLead 𝔟 g c := (lead_mono hE).trans (lead_eq_stable_lead 𝔟 hg h₀ (by omega)).le
  have hS' : lead c (n + 1) N E ≤ stableLead 𝔟 g c' ⊔ B :=
    (lead_le_sup_complement ker h h' (hE.trans (filtered_window_le_window _ _)) (hRenamed.trans (filtered_window_le_window _ _))).trans
      (sup_le_sup_right ((lead_mono hRenamed).trans (lead_eq_stable_lead 𝔟 hg h₀' (by omega)).le) _)
  have first : ValuedLattice.rel (𝔟.gradedJetSpace g c) ((swap c).cellClosure Unit (lead c (n + 1) N E)) ≤ FiniteRankModel.size2 B := by
    rw [ValuedLattice.rel, gradedJetSpace_eq_graded_jetLead, inf_eq_right.2 ((swap c).cellClosure_mono _ hS),
        FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim,
      CellDecomposition.dim_cellClosure, CellDecomposition.dim_cellClosure, dimension_stable_lead 𝔟 hg]
    exact growth_sub_common_lead_dim_le combined_hypotheses h hg 𝔟 h₀ h₁ h₁'
  have second : ValuedLattice.rel ((swap c).cellClosure Unit (lead c (n + 1) N E)) (𝔟.gradedJetSpace g c') ≤ FiniteRankModel.size2 B := by
    refine (ValuedLattice.rel_mono_left (((swap c).cellClosure_mono _ hS').trans
      (graded_subobject_le_of_contains ker combined_hypotheses h.swap h'.swap le_sup_right)) _).trans ?_
    rw [ValuedLattice.rel, gradedJetSpace_eq_graded_jetLead, inf_eq_right.2 ((swap c').cellClosure_mono _ le_sup_left),
        FiniteRankModel.val_eq_dim,
      FiniteRankModel.val_eq_dim, CellDecomposition.dim_cellClosure, CellDecomposition.dim_cellClosure]
    linarith [FiniteRankModel.dim_sup_add_dim_inf (stableLead 𝔟 g c') B, FiniteRankModel.dim_nonneg (M := M) (stableLead 𝔟 g c' ⊓ B)]
  linarith [ValuedLattice.rel_triangle (𝔟.gradedJetSpace g c) ((swap c).cellClosure Unit (lead c (n + 1) N E)) (𝔟.gradedJetSpace g c')]
end Projection

theorem gradedJetSpace_dist_le_four_dim {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M)
    (c c' : CellDecomposition M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ValuedLattice.dist2 (𝔟.gradedJetSpace g c) (𝔟.gradedJetSpace g c') ≤ 4 * FiniteRankModel.size2 B := by
  have compl : IsCompl A.toSubmodule2 B.toSubmodule2 :=
    ⟨Submodule.disjoint_def.2 fun w ha hb => mem_bot_toSubmodule_iff.1 (toSubmodule_mono hAB.inf_eq_bot.le
        (mem_inf_toSubmodule.2 ⟨ha, hb⟩)),
      codisjoint_iff_le_sup.2 fun w _ => Submodule.mem_sup.2 (mem_sup_toSubmodule.1 (toSubmodule_mono hAB.sup_eq_top.ge trivial))⟩
  let p := A.toSubmodule2.projection B.toSubmodule2 compl
  have ker : ∀ w, w ∈ B.toSubmodule2 ↔ p w = 0 := fun w => (Submodule.projection_apply_eq_zero_iff compl).symm
  have combined_hypotheses : ∀ w, w - p w ∈ B.toSubmodule2 := Submodule.sub_projection_mem compl
  have carry : ∀ {S S' : M.Sub Unit}, S = (S ⊓ A) ⊔ (S ⊓ B) → S ⊓ A = S' ⊓ A → ∀ w ∈ S.toSubmodule2, p w ∈ S'.toSubmodule2 := by
    intro S S' split e w hw
    rw [split] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_toSubmodule.1 hw
    rw [map_add, (ker b).1 hb.2, add_zero, Submodule.projection_apply_left compl ⟨a, ha.2⟩]
    exact (toSubmodule_mono e.le ha).1
  have h₁ : MapsIntegerSteps p c c' :=
    ⟨fun m => carry (hs m _ (by simp [intStep])) (he m).1, fun m => carry (hs m _ (by simp [intStep])) (he m).2⟩
  have h₂ : MapsIntegerSteps p c' c :=
    ⟨fun m => carry (hs m _ (by simp [intStep])) (he m).1.symm, fun m => carry (hs m _ (by simp [intStep])) (he m).2.symm⟩
  have h₃ : MapsIntegerSteps p c c := ⟨fun m => carry (hs m _ (by simp [intStep])) rfl, fun m => carry (hs m _ (by simp [intStep])) rfl⟩
  have h₄ : MapsIntegerSteps p c' c' := ⟨fun m => carry (hs m _ (by simp [intStep])) rfl, fun m => carry (hs m _ (by simp [intStep])) rfl⟩
  rw [ValuedLattice.valDist_eq_rel_add_rel]
  linarith [graded_jet_rel_le_twice_dim ker combined_hypotheses h₁ h₄ hg 𝔟,
      graded_jet_rel_le_twice_dim ker combined_hypotheses h₂ h₃ hg 𝔟]

end LocalModels.OppositePair
end AuxiliaryTheory
