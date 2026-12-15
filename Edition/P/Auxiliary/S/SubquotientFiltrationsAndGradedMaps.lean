/- Reading edition
Characterizes membership in lifted subquotient and graded images, proves filtration bounds
descend to subquotients, and decomposes graded image comparisons into individual
components.
-/

module

public import P.Auxiliary.C.ContractiveMapsBetweenSubquotients
public import P.Auxiliary.F.FiltrationMapsAndTruncation
public import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.LocalModels
open MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem mem_quotientLift_subquotientMap_iff (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ SubmoduleModel.quotientLift A B (upper_companion A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 := by
  have := (exists_subquotient_orderHom A B h).choose_spec Unit S x
  rwa [constPow_unit_eq, constPow_unit_eq] at this
theorem subquotientMap_inf_left (S : M.Sub Unit) : upper_companion A B h Unit (S ⊓ A) = upper_companion A B h Unit S := by
  refine le_antisymm ((upper_companion A B h Unit).mono inf_le_left) (quotientLift_le_iff2.1 fun x hx => ?_)
  rwa [mem_quotientLift_subquotientMap_iff, inf_assoc, inf_idem, ← mem_quotientLift_subquotientMap_iff A B h]
theorem subquotientMap_top : upper_companion A B h Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := surjective_subquotientMap A B h Unit ⊤
  exact top_unique (hS ▸ (upper_companion A B h Unit).mono le_top)
theorem subquotientMap_bot : upper_companion A B h Unit ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [FiniteRankModel.val_eq_dim, val_subquotientMap, bot_inf_eq, bot_inf_eq, sub_self])
theorem subquotientFiltration_step (x : M.F) (a : ℝ) : (subquotientFiltration A B h x).step a =
    upper_companion A B h Unit (x.step a) := rfl
theorem subquotientFiltration_bounded {x : M.F} {R : ℝ} (hx : x.SupportedIn R) : (subquotientFiltration A B h x).SupportedIn R :=
  ⟨fun a ha => by rw [subquotientFiltration_step, hx.low a ha, subquotientMap_top],
      fun a ha => by rw [subquotientFiltration_step, hx.high a ha, subquotientMap_bot]⟩

end Res

section Chain
variable (C : M.DescendingFlag)

theorem mem_quotientLift_gradedMap_iff (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ SubmoduleModel.quotientLift _ _ (C.gradedMap Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 := by
  refine ((C.exists_graded_map Unit).choose_spec.2.2 S x).trans ?_
  simp only [SubmoduleModel.Sub.pow_unit]

def coordinateInsertion (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem coordinateInsertion_action {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    act2 M.W (coordinateInsertion K j) y q = if q.2 = j then y () else 0 := by
  simp [arithmeticAction_apply, coordinateInsertion, ite_smul]

theorem exists_gradedMap_component_maps : ∃ ρ : ∀ j : Fin C.n, ContractiveSupHom (exists_lattice_matrix_factorization
    (C.c j.castSucc) ⊥ bot_le) C.inducedMap, ∀ S H,
    C.gradedMap Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (upper_companion (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (coordinateInsertion K j) ≤ SubmoduleModel.Sub.stack fun j : Fin C.n =>
      C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩
    refine SubmoduleModel.Sub.mem_pi2.2 fun k => ?_
    simp only [coordinateInsertion_action]
    split_ifs with hk
    exacts [hk ▸ hy, Submodule.zero_mem _]
  choose ρ hρ using fun j => exists_subquotient_contractive_map bot_le C.product_succ_le_product_castSucc
      (coordinateInsertion K j) (hA j) (by simp)
  refine ⟨ρ, fun S H => ⟨fun h j => le_trans (quotientLift_le_iff2.1 fun x hx => ?_) h,
    fun h => quotientLift_le_iff2.1 fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (hρ j _ x).1 hx
    rw [mem_quotientLift_subquotientMap_iff, sup_bot_eq] at hy
    refine (mem_quotientLift_gradedMap_iff C S x).2 fun k => Submodule.mem_sup.2
      ⟨fun _ => act2 M.W (coordinateInsertion K j) (fun u => y ((), u)) ((), k), ?_, _, SubmoduleModel.Sub.mem_pi2.1 hx k, ?_⟩
    · simp only [coordinateInsertion_action]
      split_ifs with hk
      exacts [hk ▸ hy, Submodule.zero_mem _]
    · funext i
      simp
  · choose a ha b hb e using fun j => Submodule.mem_sup.1 ((mem_quotientLift_gradedMap_iff C S x).1 hx j)
    have sum : x = ∑ j, fun q => act2 M.W (coordinateInsertion K j) (a j + b j) q.2 := by
      funext q
      simp [coordinateInsertion_action, e]
    rw [sum]
    refine Submodule.sum_mem _ fun j _ => quotientLift_le_iff2.2 (h j) ((hρ j _ _).2
      ⟨fun q => a j q.1, (mem_quotientLift_subquotientMap_iff _ ⊥ bot_le S _).2 (Submodule.mem_sup_left (ha j)), ?_⟩)
    refine SubmoduleModel.Sub.mem_pi2.2 fun k => ?_
    simp only [Pi.sub_apply, coordinateInsertion_action]
    split_ifs with hk
    · simpa [hk] using hb j
    · rw [sub_self]
      exact Submodule.zero_mem _
end Chain

end AuxiliaryTheory.LocalModels
