/- Reading edition
Uses degree invariance under reindexing, additivity over stacked submodules, and the
integer step formula to compute the jet filtration submodule degree.
-/

import P.NumberFields.M.MatrixAndSectionDegreeEstimatesPart2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels SubmoduleModel.Sub

namespace LamDegreeFormula
variable (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem deg_eq_of_mem_reindex (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toEquivariantModel.Generated S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, act2 A.M.W (equivMatrix A.F e) x = fun k => x (e.symm k) :=
    arithmeticAction_of_selection_entries e.symm _ (fun k => by simp [equivMatrix]) fun k i hi => by
      simp only [equivMatrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (ext2 fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem deg_eq_zero_of_isEmpty [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => ext2 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toEquivariantModel.Generated S := eq S ▸ SubmoduleModel.Generated.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (SubmoduleModel.Generated.blockSum hS hS)
  rw [eq (SubmoduleModel.Sub.map _ _), ← eq S, A.dg.blockSum S S hS hS] at h
  linarith

theorem deg_stack (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toEquivariantModel.Generated (S j)) →
    A.dg.deg (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toEquivariantModel.Generated (S j)) → A.dg.deg (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg_eq_of_mem_reindex A ((Equiv.refl ι).prodCongr e) (SubmoduleModel.Generated.stack fun j => hS (e j)) fun x => ?_
    rw [mem_pi2, mem_pi2]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (deg_eq_zero_of_isEmpty A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toEquivariantModel.Generated (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.blockSum _ _ (hS none) (SubmoduleModel.Generated.stack hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg_eq_of_mem_reindex A e (SubmoduleModel.Generated.blockSum (hS none) (SubmoduleModel.Generated.stack hS')) fun x => ?_
    rw [mem_pi2, mem_prod2, mem_pi2, Option.forall]
    rfl

theorem deg_sigmaTensor {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toEquivariantModel.Generated (U j)) :
    A.dg.deg (LocalModels.productSub U) = ∑ j, A.dg.deg (U j) := by
  rw [← deg_stack A ι U h]
  refine deg_eq_of_mem_reindex A (Equiv.uniqueProd ι Unit) (SubmoduleModel.Generated.stack h) fun x => ?_
  rw [mem_pi2, LocalModels.mem_sigmaTensor_iff]
  rfl

theorem D_eq_neg_sum_indexWeight_of_integerStep (y : A.M.F) {R : ℕ} (hy : IsIntegerStep y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.indexWeight (y.step ((R : ℝ) - j)) := by
  rw [LocalExpansionData.D, hy.integral_eq_sum A.indexWeight A.deg_bot A.deg_top,
    SupportReduction.sum_Ioc_eq_sum_fin R fun a => A.indexWeight (y.step a)]

end LamDegreeFormula

open LamDegreeFormula in
theorem deg_lam_eq_sum_neg_degree : LamDegreeFormula := by
  intro A k E
  rw [SupportReduction.lam, deg_sigmaTensor A (U := fun i : SupportReduction.JetIndex E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [D_eq_neg_sum_indexWeight_of_integerStep A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
