/- Reading edition
Constructs graded submodules from successive intervals of a descending chain, computes
their measures, and proves that the induced transformation preserves measure and total
mass.
-/

module

public import P.Auxiliary.S.SubquotientsAndAssociatedGradedMaps
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem measure_stack {J : Type} [Fintype J] (X : J → M.Sub ι) :
    size2 (M := M) (SubmoduleModel.Sub.stack X) = ∑ j, size2 (X j) := by
  classical
  have key : ∀ s : Finset J, size2 (M := M) (SubmoduleModel.Sub.stack fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, size2 (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [dim_bot]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, dim_eq_map_add_ker (selectionMatrix R fun i => (i, j))]
      congr 2
      · refine ext2 fun y => ?_
        simp only [mem_map_reindex, mem_pi2]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk : k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine ext2 fun x => ?_
        simp only [mem_inf2, mem_pi2, mem_comap_reindex, mem_bot2]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk : k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0 : (fun i => x (i, j)) = 0 := by simpa [hj, mem_bot2] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk : k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ

theorem measure_comap_equiv (e : κ ≃ ι) (X : M.Sub κ) : size2 (M := M) (X.comap2 (selectionMatrix R e)) = size2 X := by
  rw [dim_eq_map_add_ker (selectionMatrix R e)]
  have h₁ : (X.comap2 (selectionMatrix R e)).map (selectionMatrix R e) = X := ext2 fun y => by
    simp only [mem_map_reindex, mem_comap_reindex]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.comap2 (selectionMatrix R e) ⊓ SubmoduleModel.Sub.comap2 (selectionMatrix R e) ⊥ = ⊥ :=
      bot_unique fun x hx => mem_bot2.2 <| by
    have : x ∘ e = 0 := mem_bot2.1 (mem_comap_reindex.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, dim_bot, add_zero]

namespace DescendingFlag
variable (C : M.DescendingFlag)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := SubmoduleModel.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := SubmoduleModel.Sub.pow ι (C.c j.succ)
theorem low_le_up (j : Fin C.n) : C.low ι j ≤ C.up ι j := pow_mono (C.anti j.castSucc_lt_succ.le)

def leadingCoefficientSpace (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem low_le_interval_projection (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.leadingCoefficientSpace j S := le_sup_right
theorem interval_projection_le_up (j : Fin C.n) (S : M.Sub ι) : C.leadingCoefficientSpace j S ≤ C.up ι j :=
    sup_le inf_le_right (C.low_le_up j)
theorem cell_mono_ae (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.leadingCoefficientSpace j S ≤ C.leadingCoefficientSpace j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
theorem interval_projection_eq_self {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) :
    C.leadingCoefficientSpace j S = S := by
  rw [leadingCoefficientSpace, inf_eq_left.2 h', sup_eq_left.2 h]
theorem interval_projection_idempotent (j : Fin C.n) (S : M.Sub ι) : C.leadingCoefficientSpace j
    (C.leadingCoefficientSpace j S) = C.leadingCoefficientSpace j S :=
  C.interval_projection_eq_self (C.low_le_interval_projection j S) (C.interval_projection_le_up j S)
theorem interval_projection_eq_up {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.leadingCoefficientSpace j S = C.up ι j := by
  rw [leadingCoefficientSpace, inf_eq_right.2 h, sup_eq_left.2 (C.low_le_up j)]
theorem interval_projection_eq_low {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.leadingCoefficientSpace j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
theorem measure_interval_projection_sub_low (j : Fin C.n) (S : M.Sub ι) :
    size2 (C.leadingCoefficientSpace j S) - size2 (C.low ι j) = size2 (S ⊓ C.up ι j) - size2 (S ⊓ C.low ι j) := by
  have := dim_sup_add_dim_inf (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.low_le_up j)] at this
  rw [leadingCoefficientSpace]; linarith

abbrev UpperStack : Type u := (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.castSucc).1
def weightLevelSet (ι : Type) : (ι → C.UpperStack) →ₗ[R] (ι → C.inducedMap.W) :=
  LinearMap.compLeft ((SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def matrixBlock (ι : Type) (j : Fin C.n) : (ι → C.UpperStack) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem quotient_map_surjective2 : Function.Surjective (C.weightLevelSet ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
theorem matrix_block_mem_up (x : ι → C.UpperStack) (j : Fin C.n) : C.matrixBlock ι j x ∈ (C.up ι j).1 :=
  mem_step_iff_fixed.2 fun i => mem_pi2.1 (x i).2 j
theorem exists_representative_of_blocks (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.matrixBlock ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, mem_pi2.2 fun j => mem_step_iff_fixed.1 (hy j) i⟩, fun _ => rfl⟩
theorem quotient_eq_iff_block_sub_mem_low (x x' : ι → C.UpperStack) :
    C.weightLevelSet ι x = C.weightLevelSet ι x' ↔ ∀ j, C.matrixBlock ι j x - C.matrixBlock ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, mem_step_iff_fixed]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact mem_pi2
omit [Fintype κ] in
theorem quotient_matrix_action (t : Matrix κ ι R) (x : ι → C.UpperStack) : C.weightLevelSet κ (act2 C.UpperStack t x) =
    act2 C.inducedMap.W t (C.weightLevelSet ι x) := by
  funext k
  simp only [arithmeticAction_apply]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
theorem matrix_block_action (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.UpperStack) :
    C.matrixBlock κ j (act2 C.UpperStack t x) = act2 M.W t (C.matrixBlock ι j x) := by
  funext k
  simp [matrixBlock, arithmeticAction_apply]

def gradedSubmodule (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.inducedMap.W) :=
  (⨅ j, (C.leadingCoefficientSpace j (S j)).1.comap (C.matrixBlock ι j)).map (C.weightLevelSet ι)
theorem quotient_mem_graded_submodule_iff (S : Fin C.n → M.Sub ι) (x : ι → C.UpperStack) :
    C.weightLevelSet ι x ∈ C.gradedSubmodule S ↔ ∀ j, C.matrixBlock ι j x ∈ (C.leadingCoefficientSpace j (S j)).1 := by
  simp only [gradedSubmodule, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.low_le_interval_projection j (S j) ((C.quotient_eq_iff_block_sub_mem_low x' x).1 e j))
def stepIndex (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem lift_graded_submodule_eq_stack_comap (S : Fin C.n → M.Sub ι) : SubmoduleModel.quotientLift _ _ (C.gradedSubmodule S) =
    ((SubmoduleModel.Sub.stack fun j => C.leadingCoefficientSpace j (S j)).comap2 (selectionMatrix R (C.stepIndex ι))).1 := by
  ext x
  rw [mem_comap_reindex, mem_pi2]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.quotient_mem_graded_submodule_iff S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h : ∀ i, (fun k => x (i, k)) ∈ (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      mem_pi2.2 fun j => mem_step_iff_fixed.1 (C.interval_projection_le_up j _ (hx j)) i
    exact ⟨h, (C.quotient_mem_graded_submodule_iff S fun i => ⟨_, h i⟩).2 hx⟩
theorem graded_submodule_mem (S : Fin C.n → M.Sub ι) : C.gradedSubmodule S ∈ C.inducedMap.D ι := by
  change SubmoduleModel.quotientLift _ _ (C.gradedSubmodule S) ∈ M.D _
  rw [lift_graded_submodule_eq_stack_comap]
  exact Subtype.property _
def gradedFamily (S : Fin C.n → M.Sub ι) : C.inducedMap.Sub ι := ⟨C.gradedSubmodule S, C.graded_submodule_mem S⟩
theorem quotient_mem_graded_family_iff {S : Fin C.n → M.Sub ι} {x : ι → C.UpperStack} :
    C.weightLevelSet ι x ∈ (C.gradedFamily S).1 ↔ ∀ j, C.matrixBlock ι j x ∈ (C.leadingCoefficientSpace j (S j)).1 :=
        C.quotient_mem_graded_submodule_iff S x
theorem le_of_quotient_mem {A B : C.inducedMap.Sub ι} (h : ∀ x, C.weightLevelSet ι x ∈ A.1 →
    C.weightLevelSet ι x ∈ B.1) : A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.quotient_map_surjective2 z
  exact h x hz
theorem ext_of_quotient_mem_iff {A B : C.inducedMap.Sub ι} (h : ∀ x, C.weightLevelSet ι x ∈ A.1 ↔ C.weightLevelSet ι x ∈ B.1) : A = B :=
  le_antisymm (C.le_of_quotient_mem fun x => (h x).1) (C.le_of_quotient_mem fun x => (h x).2)

theorem graded_family_le_of_projection_le {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.leadingCoefficientSpace j (S j) ≤
    C.leadingCoefficientSpace j (S' j)) :
    C.gradedFamily S ≤ C.gradedFamily S' := C.le_of_quotient_mem fun _ hx => C.quotient_mem_graded_family_iff.2 fun j =>
        h j (C.quotient_mem_graded_family_iff.1 hx j)
theorem graded_family_eq_of_projection_eq {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.leadingCoefficientSpace j (S j) =
    C.leadingCoefficientSpace j (S' j)) :
    C.gradedFamily S = C.gradedFamily S' := le_antisymm (C.graded_family_le_of_projection_le fun j =>
        (h j).le) (C.graded_family_le_of_projection_le fun j => (h j).ge)
theorem graded_family_projection (S : Fin C.n → M.Sub ι) : C.gradedFamily (fun j => C.leadingCoefficientSpace j (S j)) =
    C.gradedFamily S :=
  C.graded_family_eq_of_projection_eq fun j => C.interval_projection_idempotent j _
theorem graded_family_eq_top {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.gradedFamily S = ⊤ :=
  top_unique (C.le_of_quotient_mem fun x _ => C.quotient_mem_graded_family_iff.2 fun j =>
      C.interval_projection_eq_up (h j) ▸ C.matrix_block_mem_up x j)
theorem graded_family_eq_bot {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.gradedFamily S = ⊥ :=
  bot_unique (C.le_of_quotient_mem fun x hx => mem_bot2.2 <| by
    rw [← (C.weightLevelSet ι).map_zero, quotient_eq_iff_block_sub_mem_low]
    intro j
    simpa [C.interval_projection_eq_low (h j)] using C.quotient_mem_graded_family_iff.1 hx j)

theorem graded_eq_constant_family (S : M.Sub ι) : C.gradedMap ι S = C.gradedFamily fun _ => S := C.ext_of_quotient_mem_iff fun x => by
  have h := (C.exists_graded_map ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [quotient_mem_graded_family_iff]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem measure_graded_family (S : Fin C.n → M.Sub ι) :
    size2 (M := C.inducedMap) (C.gradedFamily S) = ∑ j, (size2 (C.leadingCoefficientSpace j (S j)) - size2 (C.low ι j)) := by
  have e : ∀ T : Fin C.n → M.Sub ι, (⟨SubmoduleModel.quotientLift _ _ (C.gradedFamily T).1, (C.gradedFamily T).2⟩ :
      M.Sub (ι × Unit × Fin C.n)) =
      (SubmoduleModel.Sub.stack fun j => C.leadingCoefficientSpace j (T j)).comap2 (selectionMatrix R (C.stepIndex ι)) :=
          fun T => Subtype.ext (C.lift_graded_submodule_eq_stack_comap T)
  rw [size2, ← C.graded_family_eq_bot (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨SubmoduleModel.quotientLift _ _ (C.gradedFamily S).1, (C.gradedFamily S).2⟩
    ⟨SubmoduleModel.quotientLift _ _ (C.gradedFamily (C.low ι)).1, (C.gradedFamily (C.low ι)).2⟩).toReal = _
  simp only [e, C.interval_projection_eq_low le_rfl]
  rw [rel_toReal_eq_dim_sub (comap_mono2 _ (pi_mono2 fun j => C.low_le_interval_projection j _)), measure_comap_equiv,
      measure_comap_equiv,
    measure_stack, measure_stack, Finset.sum_sub_distrib]

theorem graded_family_inf (S S' : Fin C.n → M.Sub ι) :
    C.gradedFamily S ⊓ C.gradedFamily S' = C.gradedFamily fun j => C.leadingCoefficientSpace j (S j) ⊓
        C.leadingCoefficientSpace j (S' j) := C.ext_of_quotient_mem_iff fun x => by
  have e : ∀ j, C.leadingCoefficientSpace j (C.leadingCoefficientSpace j (S j) ⊓ C.leadingCoefficientSpace j (S' j)) =
      C.leadingCoefficientSpace j (S j) ⊓ C.leadingCoefficientSpace j (S' j) := fun j =>
    C.interval_projection_eq_self (le_inf (C.low_le_interval_projection _ _) (C.low_le_interval_projection _ _))
        (inf_le_left.trans (C.interval_projection_le_up _ _))
  simp only [mem_inf2, quotient_mem_graded_family_iff, e, forall_and]

theorem graded_family_sup (S S' : Fin C.n → M.Sub ι) :
    C.gradedFamily S ⊔ C.gradedFamily S' = C.gradedFamily fun j => C.leadingCoefficientSpace j (S j) ⊔
        C.leadingCoefficientSpace j (S' j) := by
  have e : ∀ j, C.leadingCoefficientSpace j (C.leadingCoefficientSpace j (S j) ⊔ C.leadingCoefficientSpace j (S' j)) =
      C.leadingCoefficientSpace j (S j) ⊔ C.leadingCoefficientSpace j (S' j) := fun j =>
    C.interval_projection_eq_self ((C.low_le_interval_projection _ _).trans le_sup_left)
        (sup_le (C.interval_projection_le_up _ _) (C.interval_projection_le_up _ _))
  refine le_antisymm (sup_le (C.graded_family_le_of_projection_le fun j => (e j).symm ▸ le_sup_left)
    (C.graded_family_le_of_projection_le fun j => (e j).symm ▸ le_sup_right)) (C.le_of_quotient_mem fun x hx => ?_)
  simp only [quotient_mem_graded_family_iff, e, mem_sup2] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.exists_representative_of_blocks y fun j => C.interval_projection_le_up j _ (hy j)
  refine mem_sup2.2 ⟨C.weightLevelSet ι y', C.quotient_mem_graded_family_iff.2 fun j => hy' j ▸ hy j,
      C.weightLevelSet ι (x - y'), C.quotient_mem_graded_family_iff.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j

theorem map_graded_family (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.gradedFamily S).map t = C.gradedFamily fun j => (S j ⊓ C.up ι j).map t := by
  have e : ∀ j, C.leadingCoefficientSpace j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [leadingCoefficientSpace, inf_eq_left.2 ((map_mono2 t inf_le_right).trans (map_pow_le t _))]
  refine le_antisymm (map_le_iff_le_comap2.2 (C.le_of_quotient_mem fun x hx => ?_)) (C.le_of_quotient_mem fun x hx => ?_)
  · rw [mem_comap2, ← quotient_matrix_action, quotient_mem_graded_family_iff]
    intro j
    have : (C.leadingCoefficientSpace j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [leadingCoefficientSpace, SubmoduleModel.Sub.map_sup2]
      exact sup_le_sup_left (map_pow_le t _) _
    rw [matrix_block_action, e]
    exact this ⟨_, C.quotient_mem_graded_family_iff.1 hx j, rfl⟩
  · simp only [quotient_mem_graded_family_iff, e, mem_sup2, mem_map2] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.exists_representative_of_blocks w fun j => (hw j).2
    refine ⟨C.weightLevelSet ι w', C.quotient_mem_graded_family_iff.2 fun j => hw' j ▸ (le_sup_left :
        _ ≤ C.leadingCoefficientSpace j (S j)) (hw j), ?_⟩
    rw [← quotient_matrix_action, eq_comm, quotient_eq_iff_block_sub_mem_low]
    intro j
    rw [matrix_block_action, hw', hy, ← h, add_sub_cancel_left]
    exact hz j

theorem comap_graded_family (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.gradedFamily S).comap2 t = C.gradedFamily fun j => (C.leadingCoefficientSpace j (S j)).comap2 t :=
        C.ext_of_quotient_mem_iff fun x => by
  rw [mem_comap2, ← quotient_matrix_action, quotient_mem_graded_family_iff, quotient_mem_graded_family_iff]
  refine forall_congr' fun j => ?_
  have low : C.low ι j ≤ (C.leadingCoefficientSpace j (S j)).comap2 t :=
      map_le_iff_le_comap2.1 ((map_pow_le t _).trans (C.low_le_interval_projection j _))
  have e : C.leadingCoefficientSpace j ((C.leadingCoefficientSpace j (S j)).comap2 t) =
      (C.leadingCoefficientSpace j (S j)).comap2 t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.low_le_up j))
  rw [matrix_block_action, e]
  exact ⟨fun h => ⟨h, C.matrix_block_mem_up x j⟩, fun h => h.1⟩

theorem interval_projection_block_sum (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.leadingCoefficientSpace j (S.blockSum T) = (C.leadingCoefficientSpace j S).blockSum (C.leadingCoefficientSpace j T) := by
  simp only [leadingCoefficientSpace, up, low, pow_sum_eq_block_sum, prod_inf_prod, prod_sup]

def gradedTransformation : DimensionPreservingMap M C.inducedMap where
  inducedMap ι _ := C.gradedMap ι
  rank_split_eq ι _ := (C.exists_graded_map ι).choose_spec.1
  split_top ι _ := (C.exists_graded_map ι).choose_spec.2.1
  map_le t A := by
    rw [graded_eq_constant_family, graded_eq_constant_family, map_graded_family]
    exact C.graded_family_le_of_projection_le fun j => C.cell_mono_ae j (map_mono2 t inf_le_left)
  le_comap t B := by
    rw [graded_eq_constant_family, graded_eq_constant_family, comap_graded_family]
    refine C.graded_family_le_of_projection_le fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (map_le_iff_le_comap2.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((map_mono2 t inf_le_left).trans (map_comap_le2 t B))
      ((map_mono2 t inf_le_right).trans (map_pow_le t _)))
  split_sum A B := C.ext_of_quotient_mem_iff fun x => by
    rw [graded_eq_constant_family, graded_eq_constant_family, graded_eq_constant_family, mem_prod2, quotient_mem_graded_family_iff]
    simp only [interval_projection_block_sum, mem_prod2, forall_and]
    exact and_congr (C.quotient_mem_graded_family_iff (x := fun i => x (.inl i))).symm (C.quotient_mem_graded_family_iff (x :=
        fun i => x (.inr i))).symm

theorem measure_graded (S : M.Sub ι) : size2 (M := C.inducedMap) (C.gradedMap ι S) = size2 S := (C.exists_graded_map ι).choose_spec.1 S
theorem graded_top : C.gradedMap ι ⊤ = ⊤ := (C.exists_graded_map ι).choose_spec.2.1
theorem graded_bot : C.gradedMap ι ⊥ = ⊥ := by rw [graded_eq_constant_family]; exact C.graded_family_eq_bot fun _ => bot_le
theorem graded_mass_eq : C.inducedMap.mass2 = M.mass2 := by rw [mass2, ← graded_top, measure_graded, mass2]

end DescendingFlag
end FiniteRankModel
end AuxiliaryTheory
