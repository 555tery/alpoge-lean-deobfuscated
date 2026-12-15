/- Reading edition
Constructs graded families along descending flags and uses dimension and coordinate
product identities to establish closure, independence, and preservation of lattice and
matrix operations.
-/

module

public import P.Auxiliary.C.ChainGradedSubmodulesAndMeasure
public import P.Auxiliary.I.IndependentFamiliesAndDistanceAddition

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem SubmoduleModel.Sub.mem_rowColumnProduct {M : SubmoduleModel.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.vectorTimesRow T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_pi2 (mem_comap2.trans ?_)
  rw [arithmeticAction_of_selection_entries Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_pi2

namespace SubmoduleModel.Closed2
variable {M : SubmoduleModel.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubmoduleModel.Closed2 𝒲)
include c
theorem top_mem2 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
theorem pow_mem_scaled_span {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [pow_eq_finset_inf_comap]
  exact Finset.inf_induction (c.top_mem2 ι) c.inf fun _ _ => c.comap _ _ h
end SubmoduleModel.Closed2

namespace FiniteRankModel
variable {M : FiniteRankModel.{u} R} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 otherFamily) (c : SubmoduleModel.Closed2 𝒲) (c' : SubmoduleModel.Closed2 otherFamily)
include h c c'
theorem sup_inf_pow_distrib {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ otherFamily Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (eq_of_le_of_dim_le (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := dim_sup_add_dim_inf (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.val_inf_pow_eq_mul c c' hS hU, h.val_inf_pow_eq_mul c c' hS' hU,
    h.val_inf_pow_eq_mul c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.val_inf_pow_eq_mul c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (dim_sup_add_dim_inf S S')]
  exact le_of_eq (by ring)
theorem map_inf_pow (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ otherFamily Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (eq_of_le_of_dim_le (le_inf (map_mono2 t inf_le_left) ((map_mono2 t inf_le_right).trans (map_pow_le t U)))
    ?_).symm
  have h₁ := dim_eq_map_add_ker t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.val_inf_pow_eq_mul c c' hS hU,
    h.val_inf_pow_eq_mul c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, dim_eq_map_add_ker t S] at h₁
  rw [h.val_inf_pow_eq_mul c c' (c.map t _ hS) hU]
  linarith
end Indep

theorem dim_comap_eq_dim_inf_add (t : Matrix κ ι R) (B : M.Sub κ) : size2 (M := M) (B.comap2 t) =
    size2 (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (size2 (⊤ : M.Sub ι) - size2 (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [dim_eq_map_add_ker t (B.comap2 t), map_comap_eq2, inf_eq_right.2 (comap_mono2 t bot_le), dim_eq_map_add_ker t ⊤, top_inf_eq]
  ring

namespace DescendingFlag
variable (C : M.DescendingFlag)

def gradedFamilies (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.inducedMap.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.gradedFamily S}
def gradedImages (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.inducedMap.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.gradedMap ι S}

variable {C}
theorem leadingCoefficientSpace_mem (c : SubmoduleModel.Closed2 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.leadingCoefficientSpace j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.pow_mem_scaled_span (hC _))) _ (c.pow_mem_scaled_span (hC _))

theorem closed_gradedFamilies (c : SubmoduleModel.Closed2 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : SubmoduleModel.Closed2
    (C.gradedFamilies 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.graded_family_eq_bot fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (leadingCoefficientSpace_mem c hC j (hS j)) _ (leadingCoefficientSpace_mem c hC j (hS' j)),
        C.graded_family_inf S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (leadingCoefficientSpace_mem c hC j (hS j)) _ (leadingCoefficientSpace_mem c hC j (hS' j)),
        C.graded_family_sup S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.pow_mem_scaled_span (hC _))), C.map_graded_family t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (leadingCoefficientSpace_mem c hC j (hS j)), C.comap_graded_family t S⟩

theorem product_leading_spaces_eq_sup_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.leadingCoefficientSpace j S).vectorTimesRow (C.leadingCoefficientSpace j T) =
        (C.leadingCoefficientSpace j S).vectorTimesRow T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := mem_rowColumnProduct.1 hx
    choose y hy z hz e using fun i => mem_sup2.1 (h₂ i)
    refine mem_sup2.2 ⟨fun p => y p.1 p.2, mem_rowColumnProduct.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      mem_step_iff_fixed.2 fun p => mem_step_iff_fixed.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have : (fun i => y i k) = (fun i => x (i, k)) - fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.low_le_interval_projection j S (mem_step_iff_fixed.2 fun i => mem_step_iff_fixed.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := mem_rowColumnProduct.1 hx
    exact mem_rowColumnProduct.2 ⟨h₁, fun i => (le_sup_left : _ ≤ C.leadingCoefficientSpace j T)
      ⟨h₂ i, mem_step_iff_fixed.2 fun k => mem_step_iff_fixed.1 (C.interval_projection_le_up j S (h₁ k)) i⟩⟩
  · exact mem_rowColumnProduct.2 ⟨fun k => C.low_le_interval_projection j S (mem_step_iff_fixed.2 fun i =>
      mem_step_iff_fixed.1 hx (i, k)),
      fun i => C.low_le_interval_projection j T (mem_step_iff_fixed.2 fun k => mem_step_iff_fixed.1 hx (i, k))⟩

theorem product_leading_inf_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.leadingCoefficientSpace j S).vectorTimesRow T ⊓ C.low (ι × κ) j = (C.low ι j).vectorTimesRow T := ext2 fun x => by
  simp only [mem_inf2, mem_rowColumnProduct]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => mem_step_iff_fixed.2 fun i => mem_step_iff_fixed.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.low_le_interval_projection j S (h₁ k), h₂⟩, mem_step_iff_fixed.2 fun p => mem_step_iff_fixed.1 (h₁ p.2) p.1⟩⟩

theorem gradedFamily_product_gradedMap (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.gradedFamily S).vectorTimesRow (C.gradedMap κ T) = C.gradedFamily fun j =>
        (C.leadingCoefficientSpace j (S j)).vectorTimesRow T := C.ext_of_quotient_mem_iff fun x => by
  have e : ∀ j, C.leadingCoefficientSpace j ((C.leadingCoefficientSpace j (S j)).vectorTimesRow T) =
      (C.leadingCoefficientSpace j (S j)).vectorTimesRow (C.leadingCoefficientSpace j T) := fun j => by
    rw [product_leading_spaces_eq_sup_low, leadingCoefficientSpace, inf_eq_left.2]
    exact fun y hy => mem_step_iff_fixed.2 fun p => mem_step_iff_fixed.1 (C.interval_projection_le_up j _
        ((mem_rowColumnProduct.1 hy).1 p.2)) p.1
  rw [graded_eq_constant_family, mem_rowColumnProduct, quotient_mem_graded_family_iff]
  simp only [e, mem_rowColumnProduct, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.quotient_mem_graded_family_iff (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.quotient_mem_graded_family_iff (x := fun k => x (i, k))

variable (h : M.Indep 𝒲 otherFamily) (c : SubmoduleModel.Closed2 𝒲) (c' : SubmoduleModel.Closed2 otherFamily) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem indep_gradedFamilies_gradedImages : C.inducedMap.Indep (C.gradedFamilies 𝒲) (C.gradedImages otherFamily) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [gradedFamily_product_gradedMap, measure_graded_family, measure_graded_family, measure_graded, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [measure_interval_projection_sub_low, product_leading_inf_low, inf_eq_left.2,
      h _ (leadingCoefficientSpace_mem c hC j (hS j)) _ hT, h _ (c.pow_mem_scaled_span (hC _)) _ hT,
    sub_mul]
  exact fun y hy => mem_step_iff_fixed.2 fun p => mem_step_iff_fixed.1 (C.interval_projection_le_up j _
      ((mem_rowColumnProduct.1 hy).1 p.2)) p.1

include c'
theorem gradedMap_sup {S S' : M.Sub ι} (hS : S ∈ otherFamily ι) (hS' : S' ∈ otherFamily ι) :
    C.gradedMap ι (S ⊔ S') = C.gradedMap ι S ⊔ C.gradedMap ι S' := by
  rw [graded_eq_constant_family, graded_eq_constant_family, graded_eq_constant_family, graded_family_sup, ← graded_family_projection]
  congr 1
  funext j
  rw [leadingCoefficientSpace, leadingCoefficientSpace, leadingCoefficientSpace,
      Indep.sup_inf_pow_distrib h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
theorem gradedMap_inf {S S' : M.Sub ι} (hS : S ∈ otherFamily ι) (hS' : S' ∈ otherFamily ι) :
    C.gradedMap ι (S ⊓ S') = C.gradedMap ι S ⊓ C.gradedMap ι S' := by
  refine eq_of_le_of_dim_le ((C.gradedMap ι).monotone.map_inf_le S S') ?_
  have h₁ := dim_sup_add_dim_inf (C.gradedMap ι S) (C.gradedMap ι S')
  rw [← gradedMap_sup h c c' hC hS hS', measure_graded, measure_graded, measure_graded, ← dim_sup_add_dim_inf S S'] at h₁
  rw [measure_graded]
  linarith
theorem gradedMap_map (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ otherFamily ι) :
    C.gradedMap κ (S.map t) = (C.gradedMap ι S).map t := by
  rw [graded_eq_constant_family, graded_eq_constant_family, map_graded_family]
  refine C.graded_family_eq_of_projection_eq fun j => ?_
  rw [← Indep.map_inf_pow h.symm c' c t hS (hC _), leadingCoefficientSpace, leadingCoefficientSpace, inf_assoc, inf_idem]
theorem gradedMap_comap (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ otherFamily κ) :
    C.gradedMap ι (S.comap2 t) = (C.gradedMap κ S).comap2 t := by
  refine eq_of_le_of_dim_le (C.gradedTransformation.le_comap t S) ?_
  rw [dim_comap_eq_dim_inf_add, measure_graded, dim_comap_eq_dim_inf_add, ← graded_top, ← gradedMap_map h c c' hC t (c'.top_mem2 ι),
    ← gradedMap_inf h c c' hC (c'.map t _ (c'.top_mem2 ι)) hS, measure_graded, measure_graded, measure_graded]

theorem closed_gradedImages : SubmoduleModel.Closed2 (C.gradedImages otherFamily) where
  bot ι _ := ⟨⊥, c'.bot ι, C.graded_bot.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (gradedMap_inf h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (gradedMap_sup h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (gradedMap_map h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (gradedMap_comap h c c' hC t hS).symm⟩

theorem inf_leading_le_leading_inf (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ otherFamily Unit) :
    C.leadingCoefficientSpace j U ⊓ C.leadingCoefficientSpace j V ≤ C.leadingCoefficientSpace j (U ⊓ V) := by
  have h₁ : C.leadingCoefficientSpace j U ⊓ C.leadingCoefficientSpace j V ≤ C.leadingCoefficientSpace j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _ : C.leadingCoefficientSpace j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.low_le_interval_projection j U)]
  have h₂ := h.sup_inf_pow_distrib c c' (c.inf _ hU _ (c.pow_mem_scaled_span (ι := Unit) (hC j.castSucc)))
    (c.pow_mem_scaled_span (ι := Unit) (hC j.succ)) hV
  rw [pow_unit V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [leadingCoefficientSpace, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left

end DescendingFlag
end FiniteRankModel
end AuxiliaryTheory
