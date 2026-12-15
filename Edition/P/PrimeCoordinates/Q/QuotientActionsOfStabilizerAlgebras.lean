/- Reading edition
Constructs the algebra homomorphism induced by stabilizing endomorphisms on a quotient and
proves compatibility with submodule images, arbitrary suprema, and invariant submodules.
-/

module

public import P.Auxiliary.S.SubquotientMapsAndFiltrationLimits
public import P.PrimeCoordinates.G.GradedBlocksAndTailStabilizers

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open SubmoduleModel LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (O : M.Sub Unit)

def weightLevelSet : M.W →ₗ[K] (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quotient_map_surjective : Function.Surjective (weightLevelSet O) := fun y => by
  obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x (), rfl⟩

variable {O}

theorem quotientMap_eq_zero_iff {w : M.W} : weightLevelSet O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem stab_preserves_quotientMap_kernel {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Stab f O) {w :
    M.W} (hw : weightLevelSet O w = 0) : weightLevelSet O (f.1 w) = 0 :=
  quotientMap_eq_zero_iff.2 (hf ⟨_, quotientMap_eq_zero_iff.1 hw, rfl⟩)

theorem mem_quotient_image_iff {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (upper_companion ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => weightLevelSet O (x i)) = y := by
  have spec (x : ι → M.W) : (fun i => weightLevelSet O (x i)) ∈ (upper_companion ⊤ O le_top ι S).1 ↔
      x ∈ (S ⊔ productSub fun _ => O).1 := by
    have h := (exists_subquotient_orderHom ⊤ O le_top).choose_spec ι S fun p => x p.1
    rw [sigmaTensor_top, inf_top_eq] at h
    exact Iff.trans ⟨fun h => ⟨fun _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩ h
  constructor
  · intro hy
    choose z hz using fun i => quotient_map_surjective O (y i)
    obtain rfl : (fun i => weightLevelSet O (z i)) = y := funext hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.mem_sup2.1 ((spec z).1 hy)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, quotientMap_eq_zero_iff.2 ((mem_sigmaTensor_iff _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact (spec x).2 (Submodule.mem_sup_left hx)

theorem quotient_image_top : upper_companion ⊤ O le_top Unit ⊤ = ⊤ := top_le_iff.1 fun y _ => by
  obtain ⟨w, hw⟩ := quotient_map_surjective O (y ())
  exact mem_quotient_image_iff.2 ⟨fun _ => w, trivial, funext fun _ => hw⟩

theorem quotient_image_le_iff {S T : M.Sub Unit} : upper_companion ⊤ O le_top Unit S ≤ upper_companion ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, e⟩ := mem_quotient_image_iff.1 (h (mem_quotient_image_iff.2 ⟨x, hx, rfl⟩))
    refine Sub.mem_sup2.2 ⟨a, ha, x - a, (quotientMap_eq_zero_iff (w := x () - a ())).1 ?_, add_sub_cancel a x⟩
    rw [map_sub, congrFun e (), sub_self]
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := mem_quotient_image_iff.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.mem_sup2.1 (h hx)
    refine mem_quotient_image_iff.2 ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (quotientMap_eq_zero_iff (w := b i)).2 hb, add_zero]

theorem quotient_image_iSup {J : Sort*} (A : J → M.Sub Unit) :
    upper_companion ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, upper_companion ⊤ O le_top Unit (A j) := by
  refine le_antisymm ?_ (iSup_le fun j => (upper_companion ⊤ O le_top Unit).mono (le_iSup A j))
  obtain ⟨T, hT⟩ := surjective_subquotientMap ⊤ O le_top Unit (⨆ j, upper_companion ⊤ O le_top Unit (A j))
  rw [← hT, quotient_image_le_iff]
  exact iSup_le fun j => quotient_image_le_iff.1 (hT ▸ le_iSup (fun j => upper_companion ⊤ O le_top Unit (A j)) j)

theorem dim_quotient_image_le (S : M.Sub Unit) : FiniteRankModel.size2 (upper_companion ⊤ O le_top Unit S) ≤ FiniteRankModel.size2 S := by
  rw [val_subquotientMap, sigmaTensor_top, inf_top_eq]
  exact sub_le_self _ (FiniteRankModel.dim_nonneg _)

theorem exists_lift_endomorphism {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Stab f O) :
    ∃ g : (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top).toSubmoduleModel.endomorphismAlgebra,
        ∀ w, g.1 (weightLevelSet O w) = weightLevelSet O (f.1 w) := by
  obtain ⟨s, hs⟩ := (weightLevelSet O).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (quotient_map_surjective O))
  have key : ∀ w, (weightLevelSet O ∘ₗ f.1 ∘ₗ s) (weightLevelSet O w) = weightLevelSet O (f.1 w) := fun w => by
    have h : weightLevelSet O (s (weightLevelSet O w) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    simpa only [map_sub, sub_eq_zero, LinearMap.comp_apply] using stab_preserves_quotientMap_kernel hf h
  refine ⟨⟨weightLevelSet O ∘ₗ f.1 ∘ₗ s, (upper_companion ⊤ O le_top _ (evalGraphClosure f)).1,
      (upper_companion ⊤ O le_top _ (evalGraphClosure f)).2, fun y => ?_⟩, key⟩
  rw [mem_quotient_image_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, ← mem_endGraph.1 hx]
  · intro hy
    obtain ⟨w, hw⟩ := quotient_map_surjective O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => w) fun _ => f.1 w, mem_endGraph.2 rfl, funext fun | .inl () => hw | .inr () => ?_⟩
    rw [hy, ← hw, key]
    rfl

private theorem ext_on_levels {g g' : (LocalModels.exists_lattice_matrix_factorization ⊤ O
    le_top).toSubmoduleModel.endomorphismAlgebra} (h : ∀ w, g.1 (weightLevelSet O w) =
    g'.1 (weightLevelSet O w)) : g = g' :=
  Subtype.ext (LinearMap.ext ((quotient_map_surjective O).forall.2 h))

variable (O) in
theorem exists_quotient_action_hom : ∃ Φ : stabilizerAlgebra O →ₐ[K]
    (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top).toSubmoduleModel.endomorphismAlgebra,
    ∀ f w, (Φ f).1 (weightLevelSet O w) = weightLevelSet O (f.1.1 w) := by
  choose φ h using fun f : stabilizerAlgebra O => exists_lift_endomorphism f.2
  refine ⟨AlgHom.mk' ⟨⟨⟨φ, ext_on_levels fun w => h 1 w⟩, fun f g => ext_on_levels fun w => ?_⟩, ext_on_levels fun w => ?_,
    fun f g => ext_on_levels fun w => ?_⟩ fun c f => ext_on_levels fun w => ?_, h⟩
  · exact (h _ w).trans ((h f _).symm.trans (congrArg (φ f).1 (h g w).symm))
  · exact (h _ w).trans (map_zero _)
  · exact (h _ w).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (h f w).symm (h g w).symm))
  · exact (h _ w).trans ((map_smul _ _ _).trans (congrArg (c • ·) (h f w).symm))

variable (O) in
def quotientAction2 : stabilizerAlgebra O →ₐ[K] (LocalModels.exists_lattice_matrix_factorization ⊤ O
    le_top).toSubmoduleModel.endomorphismAlgebra := (exists_quotient_action_hom O).choose

theorem quotientAction_apply (f : stabilizerAlgebra O) (w : M.W) : (quotientAction2 O f).1 (weightLevelSet O w) =
    weightLevelSet O (f.1.1 w) :=
  (exists_quotient_action_hom O).choose_spec f w

theorem quotient_image_map (f : stabilizerAlgebra O) (S : M.Sub Unit) :
    (upper_companion ⊤ O le_top Unit S).mapEnd (quotientAction2 O f) = upper_companion ⊤ O le_top Unit (S.mapEnd f.1) := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_quotient_image_iff.1 hz
    exact mem_quotient_image_iff.2 ⟨_, ⟨x, hx, rfl⟩, funext fun i => (quotientAction_apply f _).symm⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := mem_quotient_image_iff.1 hy
    exact ⟨_, mem_quotient_image_iff.2 ⟨x, hx, rfl⟩, funext fun i => quotientAction_apply f _⟩

theorem endoRange_lift (f : stabilizerAlgebra O) : endoRange (quotientAction2 O f) = upper_companion ⊤ O le_top Unit (endoRange f.1) := by
  rw [endoRange, ← quotient_image_top, quotient_image_map, endoRange]

theorem quotientAction_eq_zero_of_range_le {f : stabilizerAlgebra O} (h : endoRange f.1 ≤ O) : quotientAction2 O f = 0 :=
  ext_on_levels fun w => (quotientAction_apply f w).trans (quotientMap_eq_zero_iff.2 (h ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.stabilizesTransportedSubmodule {f : stabilizerAlgebra O} {T : M.Sub Unit} (h : Stab f.1 T) :
    Stab (quotientAction2 O f) (upper_companion ⊤ O le_top Unit T) :=
  (quotient_image_map f T).trans_le ((upper_companion ⊤ O le_top Unit).mono h)
end AuxiliaryTheory.PrimeCoordinates
