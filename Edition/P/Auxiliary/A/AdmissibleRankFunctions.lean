/- Reading edition
Defines admissible length functions on a submodule system, monotone and additive over
kernel and image of matrix maps, and derives vanishing on zero, block-sum additivity, a
sup–inf identity and an induced measured relation.
-/

module

public import P.Auxiliary.M.MeasuredSubmoduleSystemsPart2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.RankRealization2

variable {R : Type} [CommRing R] {M : SubmoduleModel.{0} R}

structure IsAdmissibleZeta (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  rankAdd : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ SubmoduleModel.Sub.comap2 t ⊥) + l (A.map t)

namespace IsAdmissibleZeta
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : IsAdmissibleZeta l)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem map_const_bot : l (⊥ : M.Sub ι) = 0 := by
  simpa using h.rankAdd (0 : Matrix ι ι R) (⊥ : M.Sub ι)

theorem map_eq_of_injective_on (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, act2 M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have e : A ⊓ SubmoduleModel.Sub.comap2 t ⊥ = ⊥ := le_bot_iff.1 <| SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => by
    simp at hx ⊢
    exact hA x hx.1 hx.2
  rw [h.rankAdd t A, e, h.map_const_bot, zero_add]

private theorem length_eq_of_injective_restriction {ι' : Type} [Fintype ι'] (f : ι → ι') (X : M.Sub ι') (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ f = 0 → x = 0) (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ f = y) :
    l X = l A := by
  rw [show A = X.map (selectionMatrix R f) from SubmoduleModel.Sub.ext fun y => by rw [hA, SubmoduleModel.Sub.mem_map_reindex]]
  exact (h.map_eq_of_injective_on _ X fun x hx h0 => hX x hx (by rwa [arithmeticAction_selection_apply] at h0)).symm

theorem eq_of_injective_left_projection (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A :=
  h.length_eq_of_injective_restriction _ X A (fun x hx h0 => by
    ext (i | k)
    exacts [congrFun h0 i, congrFun (hX x hx h0) k]) hA

theorem blockSum (A : M.Sub ι) (B : M.Sub κ) : l (A.blockSum B) = l A + l B := by
  rw [h.rankAdd (selectionMatrix R Sum.inl), add_comm, show (A.blockSum B).map (selectionMatrix R Sum.inl) = A from
    SubmoduleModel.Sub.ext fun y => SubmoduleModel.Sub.mem_map_reindex.trans ⟨fun ⟨x, hx, hy⟩ => hy ▸ (SubmoduleModel.Sub.mem_prod2.1 hx).1,
      fun hy => ⟨Sum.elim y 0, SubmoduleModel.Sub.mem_prod2.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩]
  congr 1
  refine h.length_eq_of_injective_restriction Sum.inr _ B (fun x hx h0 => ?_) fun y => ?_ <;>
    simp [SubmoduleModel.Sub.mem_prod2] at *
  · ext (i | k)
    exacts [congrFun hx.2 i, congrFun h0 k]
  · exact ⟨fun hy => ⟨Sum.elim 0 y, ⟨⟨A.1.zero_mem, hy⟩, rfl⟩, rfl⟩,
      fun ⟨x, hx, hy⟩ => hy ▸ hx.1.2⟩

theorem map_sup2 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.comap2 t) = l A + l B := by
  classical
  have hI : (A.blockSum B).map (Matrix.fromCols t 1) = A.map t ⊔ B := by
    ext y
    simp [Submodule.mem_sup, SubmoduleModel.Sub.mem_prod2, arithmeticAction_fromCols]
    exact ⟨fun ⟨x, ⟨ha, hb⟩, e⟩ => ⟨_, ha, _, hb, e⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, e⟩⟩
  have hK : l (A.blockSum B ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols t 1) ⊥) = l (A ⊓ B.comap2 t) := by
    refine h.eq_of_injective_left_projection _ _ (fun x hx h0 => ?_) fun y => ?_ <;>
      simp [SubmoduleModel.Sub.mem_prod2, arithmeticAction_fromCols, Function.comp_def] at *
    · simpa [h0] using hx.2
    · refine ⟨fun ⟨ha, hb⟩ => ⟨Sum.elim y (-act2 M.W t y), ⟨⟨ha, B.1.neg_mem hb⟩,
        add_neg_cancel _⟩, rfl⟩, fun ⟨x, ⟨⟨ha, hb⟩, hx⟩, e⟩ =>
          e ▸ ⟨ha, eq_neg_of_add_eq_zero_left hx ▸ B.1.neg_mem hb⟩⟩
  linarith [hI ▸ hK ▸ h.rankAdd (Matrix.fromCols t 1) (A.blockSum B), h.blockSum A B]

theorem isMeasuredSystem_limLocalRel : IsMeasuredSystem M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  rel_eq_zero_of_le hAB := by simp [inf_eq_left.2 hAB]
  rel_refl A B := by rw [inf_left_idem]
  rel_add hCB hBA := by
    rw [inf_eq_right.2 (hCB.trans hBA), inf_eq_right.2 hBA, inf_eq_right.2 hCB,
      ← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)),
      sub_add_sub_cancel]
  rel_map t A B := by
    rw [inf_eq_right.2 le_sup_right]
    congr 1
    linarith [h.map_sup2 t A B]

end IsAdmissibleZeta
end AuxiliaryTheory.RankRealization2
