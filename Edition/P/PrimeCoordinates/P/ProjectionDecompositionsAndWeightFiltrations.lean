/- Reading edition
Defines finite decompositions of the identity into orthogonal idempotents and constructs
paired filtrations from integer weights using sums of coordinate projections.
-/

module

public import P.Auxiliary.S.SaturatedFamilyGradedJetIdentities
public import P.Auxiliary.E.EndomorphismStabilityAndCellSplitting
public import P.Auxiliary.S.SubmoduleMembershipAndMatrixActions

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I : Type} [Fintype I]

def toSubmodule2 (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_unit_submodule_iff {S : M.Sub Unit} {w : M.W} : w ∈ toSubmodule2 S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem le_of_toSubmodule_le {S T : M.Sub Unit} (h : ∀ w ∈ toSubmodule2 S, w ∈ toSubmodule2 T) : S ≤ T := fun x hx => h (x ()) hx
theorem toSubmodule_mono {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ toSubmodule2 S) : w ∈ toSubmodule2 T := h hw
theorem mem_top_toSubmodule (w : M.W) : w ∈ toSubmodule2 (⊤ : M.Sub Unit) := trivial
theorem mem_bot_toSubmodule_iff {w : M.W} : w ∈ toSubmodule2 (⊥ : M.Sub Unit) ↔ w = 0 :=
  ⟨fun h => congrFun (SubmoduleModel.Sub.mem_bot2.1 h) (), fun h => SubmoduleModel.Sub.mem_bot2.2 (funext fun _ => h)⟩
theorem mem_inf_toSubmodule {S T : M.Sub Unit} {w : M.W} : w ∈ toSubmodule2 (S ⊓ T) ↔ w ∈ toSubmodule2 S ∧ w ∈ toSubmodule2 T := Iff.rfl
theorem mem_sup_toSubmodule {S T : M.Sub Unit} {w : M.W} : w ∈ toSubmodule2 (S ⊔ T) ↔ ∃ u ∈ toSubmodule2 S,
    ∃ v ∈ toSubmodule2 T, u + v = w := by
  refine ⟨fun h => ?_, fun ⟨u, hu, v, hWitness, e⟩ => SubmoduleModel.Sub.mem_sup2.2 ⟨_, hu, _, hWitness, funext fun _ => e⟩⟩
  obtain ⟨u, hu, v, hWitness, e⟩ := SubmoduleModel.Sub.mem_sup2.1 h
  exact ⟨u (), hu, v (), hWitness, congrFun e ()⟩
theorem unit_submodule_finset_sup_le {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, toSubmodule2 (A j) ≤ T) : toSubmodule2 (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S => toSubmodule2 S ≤ T) (fun w hw => ?_) (fun S hS S' hS' w hw => ?_) h
  · rw [mem_bot_toSubmodule_iff.1 hw]; exact T.zero_mem
  · obtain ⟨u, hu, v, hWitness, rfl⟩ := mem_sup_toSubmodule.1 hw
    exact T.add_mem (hS hu) (hS' hWitness)
theorem constPow_unit_eq (S : M.Sub Unit) : productSub (fun _ : Unit => S) = S :=
  SubmoduleModel.Sub.ext fun x => (mem_sigmaTensor_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem mem_idempotent_range_iff {u : M.toSubmoduleModel.endomorphismAlgebra} (hu : u * u = u) {w : M.W} :
    w ∈ toSubmodule2 (SubmoduleModel.Sub.mapEnd u ⊤) ↔ u.1 w = w := by
  have idem : ∀ w, u.1 (u.1 w) = u.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hu) w
  refine ⟨?_, fun h => ⟨fun _ => w, trivial, funext fun _ => h⟩⟩
  rintro ⟨x, -, e⟩
  rw [← show u.1 (x ()) = w from congrFun e (), idem]

macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
  Set.mem_univ, Pi.neg_apply, true_and] at *; omega))

structure ProjectionDecomposition (M : FiniteRankModel.{0} K) (I : Type) [Fintype I] where
  pr : I → M.toSubmoduleModel.endomorphismAlgebra
  idem : ∀ k, pr k * pr k = pr k
  trace_zero_on_real_span : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace ProjectionDecomposition
variable (F : ProjectionDecomposition M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.toSubmoduleModel.endomorphismAlgebra := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := SubmoduleModel.Sub.mapEnd (F.P A) ⊤

theorem P_mul_P (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.trace_zero_on_real_span k l hl.symm]) (by simp)]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB, F.idem]
theorem P_univ : F.P Set.univ = 1 := by simp [P, F.sum]
theorem P_empty : F.P ∅ = 0 := by simp [P]
theorem P_inter_add_compl (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]
theorem sum_P_inter_fibers {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> simp [hA]

theorem p_apply_p (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.P_mul_P A B)) w
theorem p_univ_apply (w : M.W) : F.p Set.univ w = w := by rw [p, P_univ]; rfl
theorem p_empty_apply (w : M.W) : F.p ∅ w = 0 := by rw [p, P_empty]; rfl
theorem p_inter_add_compl_apply (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.P_inter_add_compl A B)) w
theorem sum_p_inter_fibers_apply {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have := LinearMap.congr_fun (congrArg Subtype.val (F.sum_P_inter_fibers h (Finset.univ.image h) A)) w
  simpa [p] using this
theorem mem_to_submodule_iff_proj_eq_self : w ∈ toSubmodule2 (F.E A) ↔ F.p A w = w :=
    mem_idempotent_range_iff (by rw [P_mul_P, Set.inter_self])
theorem p_mem_E (A : Set I) (w : M.W) : F.p A w ∈ toSubmodule2 (F.E A) := by rw [mem_to_submodule_iff_proj_eq_self,
    p_apply_p, Set.inter_self]
variable {F}
theorem p_eq_of_agree_on_support (hw : w ∈ toSubmodule2 (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') : F.p B w = F.p B' w := by
  rw [← F.mem_to_submodule_iff_proj_eq_self.1 hw, p_apply_p, p_apply_p]
  congr 2
  ext k
  exact and_congr_left (h k)
theorem p_eq_zero_of_disjoint_support (hw : w ∈ toSubmodule2 (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 :=
  (p_eq_of_agree_on_support hw fun k hk => iff_of_false (h k hk) (Set.notMem_empty k)).trans (F.p_empty_apply w)
theorem p_eq_self_of_support_subset (hw : w ∈ toSubmodule2 (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w :=
  (p_eq_of_agree_on_support hw fun k hk => iff_of_true (h k hk) hk).trans (F.mem_to_submodule_iff_proj_eq_self.1 hw)
theorem E_mono (h : A ⊆ B) : F.E A ≤ F.E B := le_of_toSubmodule_le fun _ hw =>
    F.mem_to_submodule_iff_proj_eq_self.2 (p_eq_self_of_support_subset hw h)
theorem p_mem_E_of_inter_subset (hw : w ∈ toSubmodule2 (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B →
    k ∈ C) : F.p B w ∈ toSubmodule2 (F.E C) := by
  rw [← F.mem_to_submodule_iff_proj_eq_self.1 hw, p_apply_p]
  exact toSubmodule_mono (E_mono fun _ hl => h _ hl.2 hl.1) (F.p_mem_E _ w)
theorem mem_E_of_p_eq_zero (hw : w ∈ toSubmodule2 (F.E A)) (h0 : F.p B w = 0) {C : Set I} (h : ∀ k ∈ A, k ∉ B → k ∈ C) :
    w ∈ toSubmodule2 (F.E C) := by
  have e := F.p_inter_add_compl_apply Set.univ B w
  rw [Set.univ_inter, Set.univ_inter, h0, zero_add, p_univ_apply] at e
  exact e ▸ p_mem_E_of_inter_subset hw h
variable (F)
theorem E_univ : F.E Set.univ = ⊤ := top_unique (le_of_toSubmodule_le fun w _ => F.mem_to_submodule_iff_proj_eq_self.2 (F.p_univ_apply w))
theorem E_empty : F.E ∅ = ⊥ := bot_unique (le_of_toSubmodule_le fun w hw =>
    mem_bot_toSubmodule_iff.2 ((F.mem_to_submodule_iff_proj_eq_self.1 hw).symm.trans (F.p_empty_apply w)))
theorem E_inter (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B :=
  le_antisymm (le_inf (E_mono Set.inter_subset_left) (E_mono Set.inter_subset_right))
    (le_of_toSubmodule_le fun w hw => by rw [mem_to_submodule_iff_proj_eq_self, ← p_apply_p,
        F.mem_to_submodule_iff_proj_eq_self.1 hw.2, F.mem_to_submodule_iff_proj_eq_self.1 hw.1])
theorem E_union (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (le_of_toSubmodule_le fun w hw => ?_)
    (sup_le (E_mono Set.subset_union_left) (E_mono Set.subset_union_right))
  refine mem_sup_toSubmodule.2 ⟨_, p_mem_E_of_inter_subset hw (B := Set.univ ∩ A) fun k _ h => h.2,
    _, p_mem_E_of_inter_subset hw (B := Set.univ ∩ Aᶜ) fun k hk h => hk.resolve_left h.2, ?_⟩
  rw [p_inter_add_compl_apply, p_univ_apply]
theorem E_eq_top_of_forall_mem (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, E_univ]
theorem E_eq_bot_of_forall_not_mem (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, E_empty]
theorem is_compl_E (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← E_inter, Set.inter_compl_self, E_empty]),
    codisjoint_iff.2 (by rw [← E_union, Set.union_compl_self, E_univ])⟩
theorem E_split_by_complement (A B : Set I) : IsSplitAlong (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [IsSplitAlong, ← E_inter, ← E_inter, ← E_union, Set.inter_union_compl]
theorem val_E_union_le (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [E_union]
  linarith [ValuedLattice.val_sup_add_val_inf2 (F.E A) (F.E B), CompleteValuedLattice.val_nonneg (F.E A ⊓ F.E B)]
theorem val_E_inter_compl_of_subset (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have := ValuedLattice.val_sup_add_val_inf2 (F.E (A ∩ Bᶜ)) (F.E B)
  rw [← E_union, ← E_inter, F.E_eq_bot_of_forall_not_mem (A := _ ∩ B) (fun k hk => hk.1.2 hk.2), CompleteValuedLattice.val_bot,
    show A ∩ Bᶜ ∪ B = A by ext k; have := @h k; simp; tauto] at this
  linarith
theorem E_le_of_singletons {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine le_of_toSubmodule_le fun w hw => ?_
  rw [← F.mem_to_submodule_iff_proj_eq_self.1 hw, ← F.sum_p_inter_fibers_apply id]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k ∈ A
  · exact toSubmodule_mono ((E_mono fun l hl => hl.2).trans (h k hk)) (F.p_mem_E _ w)
  · rw [Set.eq_empty_of_forall_notMem (s := A ∩ {l | id l = k}) fun l hl => hk ((show l = k from hl.2) ▸ hl.1), p_empty_apply]
    exact Submodule.zero_mem _

def DegreeCompatible (c : LocalModels.CellDecomposition M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}

theorem is_filtration_of_bounded_integer_weights {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : IsFiltration fun a : ℝ =>
    F.E {k | a ≤ f k} := by
  refine IsFiltration.of_abs_le (fun a b h => E_mono fun k hk => h.trans hk) (fun a => ?_) ⟨-R, F.E_eq_top_of_forall_mem fun k => ?_⟩
    ⟨R + 1, F.E_eq_bot_of_forall_not_mem fun k hk => ?_⟩
  · refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => congrArg F.E (Set.ext fun k => ?_)⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [Set.mem_ofPred_eq, ← Int.ceil_le, this]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem is_integer_step_weight_filtration {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    IsIntegerStep (F.is_filtration_of_bounded_integer_weights hf).toFiltration3 R := by
  refine ⟨fun a => congrArg F.E (Set.ext fun k => ?_), F.E_eq_top_of_forall_mem fun k => ?_, F.E_eq_bot_of_forall_not_mem fun k hk => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_le, Int.ceil_le]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem exists_measurable_rep {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ∃ c : LocalModels.CellDecomposition M,
    c.R = R ∧ F.DegreeCompatible c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => by simpa using hf k
  refine ⟨⟨_, (F.is_filtration_of_bounded_integer_weights hf').toFiltration3, R, ?_,
      F.is_integer_step_weight_filtration hf⟩, rfl, fun a => ⟨rfl, by simp⟩⟩
  refine Filtration2.ext (funext fun a => ?_)
  rw [((F.is_integer_step_weight_filtration hf).box (F.is_integer_step_weight_filtration hf')).1,
      (F.is_integer_step_weight_filtration hf).box_step_eq_iSup_int (F.is_integer_step_weight_filtration hf'),
    Filtration2.zero_step]
  simp only [IsFiltration.toFiltration_step, ← E_inter]
  split_ifs with ha
  · refine top_unique (F.E_univ ▸ F.E_le_of_singletons fun k _ => le_iSup_of_le (f k) (E_mono ?_))
    rintro l rfl
    have : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply]
    omega
  · refine bot_unique (iSup_le fun n => (F.E_eq_bot_of_forall_not_mem fun k hk => ?_).le)
    have : 0 < ⌈a⌉ := Int.ceil_pos.2 (not_le.1 ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply] at hk
    omega
theorem finite_bddAbove (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun k => (f k).natAbs).bddAbove
  exact ⟨b, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hb ⟨k, rfl⟩⟩
theorem exists_represented_grading (f : I → ℤ) : ∃ c : LocalModels.CellDecomposition M, F.DegreeCompatible c f :=
  (finite_bddAbove f).elim fun _ h => (F.exists_measurable_rep h).imp fun _ => And.right
end ProjectionDecomposition
end AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
