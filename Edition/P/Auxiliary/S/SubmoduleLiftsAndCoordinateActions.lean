/- Reading edition
Establishes order and lattice identities for submodules lifted through linear maps and
proves that coordinate embeddings intertwine the corresponding matrix actions.
-/

module

public import P.Auxiliary.M.MatrixActionOnVectorFamilies

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.SubmoduleGraphs
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Q'] [Module R Q']

def four_point_height_bound (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem graded_lift_le_iff (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    four_point_height_bound j q S ≤ four_point_height_bound j q T ↔ S ≤ T := by
  rw [four_point_height_bound, four_point_height_bound, Submodule.map_le_map_iff_of_injective hj,
      Submodule.comap_le_comap_iff_of_surjective hq]

theorem above_inf (hj : Function.Injective j) (S T : Submodule R Q) :
    four_point_height_bound j q (S ⊓ T) = four_point_height_bound j q S ⊓ four_point_height_bound j q T := by
  rw [four_point_height_bound, Submodule.comap_inf, Submodule.map_inf _ hj, four_point_height_bound, four_point_height_bound]

theorem above_map_eq_sup (Z : Submodule R X) : four_point_height_bound j q (Z.map q) = Z.map j ⊔ four_point_height_bound j q ⊥ := by
  rw [four_point_height_bound, Submodule.comap_map_eq, Submodule.map_sup, four_point_height_bound, Submodule.comap_bot]

theorem above_sup (hq : Function.Surjective q) (S T : Submodule R Q) :
    four_point_height_bound j q (S ⊔ T) = four_point_height_bound j q S ⊔ four_point_height_bound j q T := by
  have image : S ⊔ T = (S.comap q ⊔ T.comap q).map q := by
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hq, Submodule.map_comap_eq_of_surjective hq]
  rw [image, above_map_eq_sup, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem above_map_comap_eq_inf_sup (Z : Submodule R Y) : four_point_height_bound j q ((Z.comap j).map q) =
    Z ⊓ four_point_height_bound j q ⊤ ⊔ four_point_height_bound j q ⊥ := by
  rw [above_map_eq_sup, Submodule.map_comap_eq, inf_comm, four_point_height_bound, four_point_height_bound,
      Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem interval_lift_map (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : four_point_height_bound j' q' (S.map a) = (four_point_height_bound j q S).map c ⊔
        four_point_height_bound j' q' ⊥ := by
  have image : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hq]
  rw [image, above_map_eq_sup, ← Submodule.map_comp, ← hcb, Submodule.map_comp, four_point_height_bound, four_point_height_bound]

theorem interval_lift_comap (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q') : four_point_height_bound j q (S.comap a) = (four_point_height_bound j' q' S).comap c ⊓
        four_point_height_bound j q ⊤ := by
  have preimage : (S.comap a).comap q = ((four_point_height_bound j' q' S).comap c).comap j := by
    rw [← Submodule.comap_comp, hab, ← Submodule.comap_comp, hcb, Submodule.comap_comp, Submodule.comap_comp, four_point_height_bound,
      Submodule.comap_map_eq_of_injective hj']
  rw [four_point_height_bound, preimage, Submodule.map_comap_eq, inf_comm, four_point_height_bound,
      four_point_height_bound, Submodule.comap_top, Submodule.map_top]
end Over

section JetIndex
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def flattenSubmodule (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_submodule_injective (A : Submodule R (κ → W)) : Function.Injective (flattenSubmodule A ι) :=
  fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrFun e (i, k))

theorem comp_left_surjective {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    {q : X →ₗ[R] Q} (hq : Function.Surjective q) : Function.Surjective (q.compLeft ι) :=
  hq.comp_left

theorem arithmetic_action_comp_left [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    (q : X →ₗ[R] Q) (t : Matrix ι' ι R) : act2 Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ act2 X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmeticAction_apply]

open Classical in
theorem kronecker_action_flatten [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    act2 W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ flattenSubmodule A ι = flattenSubmodule A ι' ∘ₗ act2 A t := by
  refine LinearMap.ext fun x => funext fun p => ?_
  simp [arithmeticAction_apply, flattenSubmodule, Fintype.sum_prod_type, Matrix.one_apply]

theorem coordinate_action_eq_apply [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => act2 (∀ i, V i) t x k i) = act2 (V i) t fun k => x k i := by
  funext k
  simp [arithmeticAction_apply]
end JetIndex

end AuxiliaryTheory.SubmoduleGraphs
