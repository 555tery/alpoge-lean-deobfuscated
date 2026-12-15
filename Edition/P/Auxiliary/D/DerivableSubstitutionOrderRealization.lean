/- Reading edition
Builds a presentation from derivable substitutions using grade exposure, showing every
compatible order on a submodule system is realized exactly by inclusion after a surjective
homomorphism.
-/

module

public import P.Auxiliary.C.CoordinateGeneratorGrowthExposure
public import P.Auxiliary.S.SubmodulePresentationQuotientModel

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.ModuleTheory
open SubmoduleModel Function Set
universe u

variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {c : M.CompatibleOrder} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_generator_for_constraint {n : ℕ} (x : Fin n → CoordIndex M) (T : M.Sub (Fin n ⊕ ι)) :
    ∃ (g : CoordinateGenerator M) (y : ι → CoordIndex M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.output ∧ g.tripleForm = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (selectionMatrix R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : CoordinateGenerator M := ⟨n, _, T.comap2 (selectionMatrix R (Sum.map id e)), x⟩
  refine ⟨g, g.output ∘ e, rfl, g.output_injective.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · show pull _ _ = _
    rw [← pull_comp, Sum.elim_comp_map]
    rfl
  · show pull x ((T.comap2 (selectionMatrix R (Sum.map id e))).map (selectionMatrix R Sum.inl)) = _
    refine congrArg (pull x) (Sub.ext fun w => ?_)
    simp only [Sub.mem_map_reindex, Sub.mem_comap_reindex]
    refine ⟨fun ⟨z, hz, h⟩ => ⟨_, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z ∘ Sum.map id e.symm, ?_, h⟩⟩
    simpa [comp_assoc] using hz

def realizedSubmodule (c : M.CompatibleOrder) {α : Type} (S : M.Sub α) : Submodule R (α → CoordIndex M →₀ R) where
  carrier := {v | IsGradeExposed c (sub2 v S)}
  zero_mem' := derivable_top.mono fun ω _ => by simp [mem_sub_iff, ev_zero4]
  add_mem' h h' := (h.inf2 h').mono fun ω ⟨h1, h2⟩ => by
    rw [mem_sub_iff, ev_add]
    exact S.1.add_mem h1 h2
  smul_mem' r _ h := h.mono fun ω h1 => by
    rw [mem_sub_iff, ev_smul]
    exact S.1.smul_mem r h1

theorem mem_derivable_substitutions_iff {α : Type} {S : M.Sub α} {v : α → CoordIndex M →₀ R} :
    v ∈ realizedSubmodule c S ↔ IsGradeExposed c (sub2 v S) := Iff.rfl

theorem derivable_substitutions_inf (A B : M.Sub ι) : realizedSubmodule c (A ⊓ B) = realizedSubmodule c A ⊓ realizedSubmodule c B := by
  ext v
  simp only [Submodule.mem_inf, mem_derivable_substitutions_iff, sub2, Sub.val_inf, Submodule.comap_inf]
  exact ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.inf2 h.2⟩

theorem derivable_substitutions_comap (t : Matrix κ ι R) (B : M.Sub κ) :
    realizedSubmodule c (B.comap2 t) = (realizedSubmodule c B).comap (act2 (CoordIndex M →₀ R) t) := by
  ext
  simp only [Submodule.mem_comap, mem_derivable_substitutions_iff, sub_matrix_action]

private theorem mem_inf_comap_iff_action_eq {n : ℕ} (t : Matrix κ ι R) (V : Matrix κ (Fin n) R) (A : M.Sub ι)
    (z : Fin n ⊕ ι → M.W) :
    z ∈ (A.comap2 (selectionMatrix R Sum.inr) ⊓ (⊥ : M.Sub κ).comap2 (t * selectionMatrix R Sum.inr - V * selectionMatrix R Sum.inl)).1 ↔
      z ∘ Sum.inr ∈ A.1 ∧ act2 M.W t (z ∘ Sum.inr) = act2 M.W V (z ∘ Sum.inl) := by
  simp only [Sub.val_inf, Submodule.mem_inf, Sub.mem_comap2, Sub.val_bot2, Submodule.mem_bot, arithmeticAction_sub_apply,
    arithmeticAction_selection_apply, sub_eq_zero]
  rw [← arithmeticAction_selection_apply (R := R) Sum.inr z, ← arithmeticAction_selection_apply (R := R) Sum.inl z, arithmeticAction_comp_apply, arithmeticAction_comp_apply]
  rfl

theorem derivable_substitutions_map_le (t : Matrix κ ι R) (A : M.Sub ι) :
    realizedSubmodule c (A.map t) ≤ (realizedSubmodule c A).map (act2 (CoordIndex M →₀ R) t) ⊔ realizedSubmodule c (⊥ : M.Sub κ) := by
  intro v hWitness
  obtain ⟨n, x, V, rfl⟩ := exists_matrix_coordinate_vectors v
  obtain ⟨g, y, -, -, -, hScaledEq2, hpre⟩ := exists_generator_for_constraint x
    (A.comap2 (selectionMatrix R Sum.inr) ⊓ (⊥ : M.Sub κ).comap2 (t * selectionMatrix R Sum.inr - V * selectionMatrix R Sum.inl))
  have hg : IsGradeExposed c g.tripleForm := IsGradeExposed.tripleForm <| hpre ▸ hWitness.mono fun ω hω => by
    rw [mem_sub_iff, ev_matrix_action, ev_coordinate_vectors, Sub.mem_map2] at hω
    obtain ⟨a, ha, haSpec⟩ := hω
    exact Sub.mem_map_reindex.2 ⟨Sum.elim (ω ∘ x) a, (mem_inf_comap_iff_action_eq t V A _).2 ⟨ha, haSpec⟩, rfl⟩
  rw [hScaledEq2] at hg
  refine Submodule.mem_sup.2 ⟨_, ⟨coordinateVectors R y, ?_, rfl⟩, _, ?_, add_sub_cancel _ _⟩
  · rw [SetLike.mem_coe, mem_derivable_substitutions_iff, sub_coordinate_vectors]
    exact hg.mono fun ω hω => ((mem_inf_comap_iff_action_eq t V A _).1 hω).1
  · refine hg.mono fun ω hω => ?_
    simpa [mem_sub_iff, ev_sub, ev_matrix_action, ev_coordinate_vectors, sub_eq_zero, comp_assoc] using
      ((mem_inf_comap_iff_action_eq t V A _).1 (mem_pull_iff.1 hω)).2.symm

def orderPresentation (c : M.CompatibleOrder) : SubmodulePresentation M (CoordIndex M →₀ R) where
  ψ := realizedSubmodule c
  map_inf2 := derivable_substitutions_inf
  map_comap2 := derivable_substitutions_comap
  map_le_sup_bot := derivable_substitutions_map_le

theorem substitutions_le_iff_compatible_le {A B : M.Sub ι} : realizedSubmodule c A ≤ realizedSubmodule c B ↔ c.le A B := by
  obtain ⟨g, y, hn, hy, hyg, hScaledEq2, hpre⟩ := exists_generator_for_constraint Fin.elim0 (A.comap2 (selectionMatrix R Sum.inr))
  have hA : pull y A = g.tripleForm := by rw [hScaledEq2, ← pull_comp, Sum.elim_comp_inr]
  have hg : IsGradeExposed c g.tripleForm := IsGradeExposed.tripleForm <| hpre ▸ derivable_top.mono fun ω _ =>
    mem_pull_iff.2 (by convert Submodule.zero_mem _)
  refine ⟨fun h => Le.congr hy ?_, fun h v hWitness => IsGradeExposed.of_le3 hWitness (sub_le_of_compatible_le v h)⟩
  rw [hA]
  exact IsGradeExposed.le_tripleForm_of_degree_zero hn (on_pull hyg B) (sub_coordinate_vectors y B ▸ h (mem_derivable_substitutions_iff.2 (by rwa [sub_coordinate_vectors, hA])))

theorem exists_quotient_realizing_order (M : SubmoduleModel.{u} R) (c : M.CompatibleOrder) : ∃ (N : SubmoduleModel.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(orderPresentation c).transportModel, (orderPresentation c).hom, fun _ _ => (orderPresentation c).hom_app_surjective,
    fun _ _ _ _ => (orderPresentation c).hom_app_le_iff_psi_le.trans substitutions_le_iff_compatible_le⟩

end AuxiliaryTheory.ModuleTheory
