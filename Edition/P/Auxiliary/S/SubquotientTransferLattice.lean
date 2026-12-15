/- Reading edition
Studies transporting submodules by pullback along a surjection then pushforward along an
injection, proving order embedding and lattice compatibility, naturality squares, and
properties of flattening submodule-valued vectors.
-/

module

public import P.Auxiliary.M.MatrixActionOnModuleTuples

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.LinearGraph
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y']
  [Module R Y'] [AddCommGroup Q'] [Module R Q']

def four_point_height_bound (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem graded_lift_le_iff (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    four_point_height_bound j q S ≤ four_point_height_bound j q T ↔ S ≤ T :=
  (Submodule.map_le_map_iff_of_injective hj _ _).trans
    (Submodule.comap_le_comap_iff_of_surjective hq)

theorem above_inf (hj : Function.Injective j) (S T : Submodule R Q) :
    four_point_height_bound j q (S ⊓ T) = four_point_height_bound j q S ⊓ four_point_height_bound j q T := by
  simp only [four_point_height_bound, Submodule.comap_inf]
  exact Submodule.map_inf _ hj

theorem above_map_eq_sup (Z : Submodule R X) : four_point_height_bound j q (Z.map q) = Z.map j ⊔ four_point_height_bound j q ⊥ := by
  simp only [four_point_height_bound, Submodule.comap_map_eq, Submodule.map_sup, Submodule.comap_bot]

theorem above_sup (hq : Function.Surjective q) (S T : Submodule R Q) :
    four_point_height_bound j q (S ⊔ T) = four_point_height_bound j q S ⊔ four_point_height_bound j q T := by
  rw [← Submodule.map_sup_comap_of_surjective hq S T, above_map_eq_sup, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem above_map_comap_eq_inf_sup (Z : Submodule R Y) :
    four_point_height_bound j q ((Z.comap j).map q) = Z ⊓ four_point_height_bound j q ⊤ ⊔ four_point_height_bound j q ⊥ := by
  rw [above_map_eq_sup, Submodule.map_comap_eq, inf_comm]
  simp only [four_point_height_bound, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem interval_lift_map (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : four_point_height_bound j' q' (S.map a) = (four_point_height_bound j q S).map c ⊔ four_point_height_bound j' q' ⊥ := by
  have hS : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp,
      Submodule.map_comap_eq_of_surjective hq]
  rw [hS, above_map_eq_sup, ← Submodule.map_comp, ← hcb, Submodule.map_comp]
  rfl

theorem interval_lift_comap (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b)
    (hcb : c ∘ₗ j = j' ∘ₗ b) (S : Submodule R Q') :
    four_point_height_bound j q (S.comap a) = (four_point_height_bound j' q' S).comap c ⊓ four_point_height_bound j q ⊤ := by
  ext y
  simp only [four_point_height_bound, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_map, Submodule.mem_top,
    true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := LinearMap.congr_fun hab x
    have h2 := LinearMap.congr_fun hcb x
    simp only [LinearMap.comp_apply] at h1 h2
    exact ⟨⟨b x, by rw [← h1]; exact hx, h2.symm⟩, x, rfl⟩
  · rintro ⟨⟨z, hz, hzSpec⟩, x, rfl⟩
    have h1 := LinearMap.congr_fun hab x
    have h2 := LinearMap.congr_fun hcb x
    simp only [LinearMap.comp_apply] at h1 h2
    obtain rfl : z = b x := hj' (hzSpec.trans h2)
    exact ⟨x, by rw [h1]; exact hz, rfl⟩
end Over

section JetIndex
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def flattenSubmodule (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_submodule_injective (A : Submodule R (κ → W)) : Function.Injective (flattenSubmodule A ι) :=
  fun _ _ h => funext fun i => Subtype.ext (funext fun k => congrFun h (i, k))

theorem comp_left_surjective {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] {q : X →ₗ[R] Q} (hq : Function.Surjective q) :
    Function.Surjective (q.compLeft ι) :=
  fun g => ⟨fun i => (hq (g i)).choose, funext fun i => (hq (g i)).choose_spec⟩

theorem arithmetic_action_comp_left [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] (q : X →ₗ[R] Q) (t : Matrix ι' ι R) :
    act2 Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ act2 X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  show ∑ i, t k i • q (x i) = q (∑ i, t k i • x i)
  simp [map_sum]

open Classical in
theorem kronecker_action_flatten [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    act2 W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ flattenSubmodule A ι =
      flattenSubmodule A ι' ∘ₗ act2 A t := by
  refine LinearMap.ext fun y => funext fun p => ?_
  obtain ⟨i', k⟩ := p
  simp [arithmeticAction_apply, flattenSubmodule, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_apply]

theorem coordinate_action_eq_apply [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => act2 (∀ i, V i) t x k i) = act2 (V i) t fun k => x k i := by
  funext k
  simp [arithmeticAction_apply, Finset.sum_apply]
end JetIndex

end AuxiliaryTheory.LinearGraph
