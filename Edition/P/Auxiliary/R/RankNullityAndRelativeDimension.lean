/- Reading edition
Shows that a monotone rank-nullity function preserves injective images, adds over block
sums, and induces a measured submodule system by relative differences.
-/

module

public import P.Auxiliary.M.MeasuredSubmoduleSystems

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.RankRealization2

variable {R : Type} [CommRing R] {M : SubmoduleModel.{0} R}

structure IsAdmissibleZeta (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  rank_nullity : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ SubmoduleModel.Sub.comap2 t ⊥) + l (A.map t)

namespace IsAdmissibleZeta
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : IsAdmissibleZeta l) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem map_const_bot : l (⊥ : M.Sub ι) = 0 := by
  have := h.rank_nullity (0 : Matrix ι ι R) ⊥
  rw [bot_inf_eq, SubmoduleModel.Sub.map_bot2] at this
  linarith

theorem map_eq_of_injective_on (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, act2 M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have : A ⊓ SubmoduleModel.Sub.comap2 t ⊥ = ⊥ := bot_unique fun x hx => hA x hx.1 hx.2
  rw [h.rank_nullity t A, this, h.map_const_bot, zero_add]

theorem eq_of_injective_left_projection (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι) (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A := by
  rw [← h.map_eq_of_injective_on (selectionMatrix R Sum.inl) X fun x hx e => ?_]
  · exact congrArg l (SubmoduleModel.Sub.ext fun y => SubmoduleModel.Sub.mem_map_reindex.trans (hA y).symm)
  · rw [arithmeticAction_selection_apply] at e
    funext k
    cases k with
    | inl i => exact congrFun e i
    | inr k => exact congrFun (hX x hx e) k

theorem blockSum (A : M.Sub ι) (B : M.Sub κ) : l (A.blockSum B) = l A + l B := by
  have hMemIffRightZero : ∀ x : ι ⊕ κ → M.W, x ∈ (SubmoduleModel.Sub.comap2 (selectionMatrix R Sum.inr) (⊥ :
      M.Sub κ)).1 ↔ x ∘ Sum.inr = 0 :=
    fun x => SubmoduleModel.Sub.mem_comap_reindex
  rw [h.rank_nullity (selectionMatrix R Sum.inr) (A.blockSum B)]
  congr 1
  · refine h.eq_of_injective_left_projection _ A (fun x hx _ => (hMemIffRightZero x).1 hx.2) fun y => ⟨fun hy => ?_, ?_⟩
    · exact ⟨Sum.elim y 0, ⟨⟨hy, B.1.zero_mem⟩, (hMemIffRightZero _).2 rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1.1
  · refine congrArg l (SubmoduleModel.Sub.ext fun y => SubmoduleModel.Sub.mem_map_reindex.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · exact ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩

theorem map_sup2 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.comap2 t) = l A + l B := by
  classical
  have hact : ∀ x : ι ⊕ κ → M.W, act2 M.W (Matrix.fromCols t 1) x = act2 M.W t (x ∘ Sum.inl) + x ∘ Sum.inr :=
    fun x => by rw [arithmeticAction_fromCols, arithmeticAction_one_apply]; rfl
  rw [← h.blockSum A B, h.rank_nullity (Matrix.fromCols t 1) (A.blockSum B), add_comm]
  congr 1
  · refine (h.eq_of_injective_left_projection _ _ (fun x hx e => ?_) fun y => ⟨fun hy => ?_, ?_⟩).symm
    · have : act2 M.W (Matrix.fromCols t 1) x = 0 := hx.2
      rwa [hact, e, map_zero, zero_add] at this
    · exact ⟨Sum.elim y (-act2 M.W t y), ⟨⟨hy.1, B.1.neg_mem hy.2⟩, (hact _).trans (add_neg_cancel _)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have e : act2 M.W t (x ∘ Sum.inl) + x ∘ Sum.inr = 0 := (hact x).symm.trans hx.2
      refine ⟨hx.1.1, SubmoduleModel.Sub.mem_comap2.2 ?_⟩
      rw [eq_neg_of_add_eq_zero_left e]
      exact B.1.neg_mem hx.1.2
  · refine congrArg l (SubmoduleModel.Sub.ext fun y => Submodule.mem_sup.trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, hVMem, rfl⟩
      exact ⟨Sum.elim u v, ⟨hu, hVMem⟩, hact _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx.1, rfl⟩, _, hx.2, (hact x).symm⟩

theorem isMeasuredSystem_limLocalRel : IsMeasuredSystem M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  rel_eq_zero_of_le e := by simp only [inf_eq_left.2 e, sub_self, ENNReal.ofReal_zero]
  rel_refl A B := by simp only [inf_left_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.2 hCB, inf_eq_right.2 hBA, inf_eq_right.2 (hCB.trans hBA)]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)), sub_add_sub_cancel]
  rel_map t A B := by
    simp only [inf_eq_right.2 (le_sup_right : B ≤ A.map t ⊔ B)]
    congr 1
    linarith [h.map_sup2 t A B]

end IsAdmissibleZeta
end AuxiliaryTheory.RankRealization2
