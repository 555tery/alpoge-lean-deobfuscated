/- Reading edition
Constructs idempotent endomorphisms for measurable cells, proves their intersection and
disjoint union laws and characterizes cell splitting by invariance under these
projections.
-/

module

public import P.Auxiliary.E.EndomorphismGraphsAndRankCompleteness
public import P.Auxiliary.M.MeasureSpaceLatticeRepresentations

@[expose] public section

open MeasureTheory
noncomputable section
namespace AuxiliaryTheory.EndomorphismTheory
universe u
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel

variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : MeasureLattice Ω (M.Sub Unit))

theorem exists_cell_projections2 : ∃ e : Set Ω → M.toSubmoduleModel.endomorphismAlgebra, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.mapEnd (e E) ⊤ = C.cell E ∧ Sub.mapEnd (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => exists_projector_of_isCompl (C.cell_isCompl hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem endo_ext_on_common_cells {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g :
    M.toSubmoduleModel.endomorphismAlgebra}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ comapEnd (f - g) ⊥ :=
    fun G hG s t x hx => mem_comapEnd.2 (mem_bot2.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have hCellLe : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ comapEnd (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.cellUnion _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← endoMap_top_eq_bot_iff, ← le_bot_iff, gc_mapEnd_comapEnd, ← (C.cell_isCompl hE).sup_eq_top]
  exact sup_le (hCellLe E hE (.inl subset_rfl)) (hCellLe _ hE.compl (.inr subset_rfl))

section MeasurableSets
variable {C} {e : Set Ω → M.toSubmoduleModel.endomorphismAlgebra} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.mapEnd (e E) ⊤ = C.cell E ∧ Sub.mapEnd (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem cell_projection_fixes_subset (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  idempotent_fixes_image_coord (he E hE).1 ((he E hE).2.1.ge (C.cell_mono_ae hG hE h.eventuallyLE hx)) ()

theorem cell_projection_zero_on_complement (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  mul_zero_annihilates_image_coord (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.cell_mono_ae hG hE.compl h.eventuallyLE hx)) ()

theorem cell_projection_univ : e Set.univ = 1 :=
  endo_ext_on_common_cells C .univ .univ fun G hG _ _ _ hx => cell_projection_fixes_subset he .univ hG hx G.subset_univ

theorem cell_projection_inter (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine endo_ext_on_common_cells C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [cell_projection_fixes_subset he hF hG hx t]
    obtain s | s := s
    · rw [cell_projection_fixes_subset he hE hG hx s, cell_projection_fixes_subset he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [cell_projection_zero_on_complement he hE hG hx s,
        cell_projection_zero_on_complement he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [cell_projection_zero_on_complement he hF hG hx t, map_zero,
      cell_projection_zero_on_complement he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem cell_projection_union_of_disjoint (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine endo_ext_on_common_cells C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [cell_projection_fixes_subset he hE hG hx s, cell_projection_zero_on_complement he hF hG hx
      (s.trans h.subset_compl_right), add_zero,
      cell_projection_fixes_subset he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [cell_projection_zero_on_complement he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [cell_projection_fixes_subset he hF hG hx t, cell_projection_fixes_subset he (hE.union hF) hG hx
        (t.trans Set.subset_union_right)]
    · rw [cell_projection_zero_on_complement he hF hG hx t, cell_projection_zero_on_complement he (hE.union hF) hG hx
        (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem cell_split_iff_projection_invariant (S : M.Sub Unit) : C.IsCellSplit S ↔ ∀ E, MeasurableSet E → Sub.mapEnd (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [mapEnd_le_iff_split (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end MeasurableSets

end AuxiliaryTheory.EndomorphismTheory
