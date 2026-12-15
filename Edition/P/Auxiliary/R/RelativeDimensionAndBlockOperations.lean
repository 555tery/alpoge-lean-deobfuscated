/- Reading edition
Establishes relative dimension inequalities, additivity over stacked submodules and block
sums, and identities relating images and inverse images under linear maps.
-/

module

public import P.Auxiliary.M.MeasuredSubmoduleSystems
public import P.Auxiliary.G.GeneratedSubmodulesAndHomDescent
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MeasuredSystem2
universe u
open SubmoduleModel SubmoduleModel.Sub

variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_self (A : M.toSubmoduleModel.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl

theorem rel_sup_left (A B : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.map_one2, comap_one] using M.rel_map 1 A B

theorem rel_eq_of_inf_eq {A B B' : M.toSubmoduleModel.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_refl, h, M.rel_refl]

theorem rel_mono_left {A A' : M.toSubmoduleModel.Sub ι} (h : A ≤ A') (B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := rel_eq_of_inf_eq M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (rel_sup_left M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.rel_refl _ _

theorem rel_anti_right (A : M.toSubmoduleModel.Sub ι) {B B' : M.toSubmoduleModel.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_refl A B, ← M.rel_refl A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_mono_antitone {A A' B B' : M.toSubmoduleModel.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (rel_mono_left M hA B).trans (rel_anti_right M A' hB)

theorem rel_triangle (A B C : M.toSubmoduleModel.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_anti_right M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_refl, M.rel_refl]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_mono_left M inf_le_right C)

theorem rel_inf_le (A B C : M.toSubmoduleModel.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (rel_eq_of_inf_eq M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (rel_mono_left M inf_le_left B)

theorem rel_sup_le (A B C : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (rel_mono_left M (sup_le_sup_left le_sup_right A) _).trans
    ((rel_sup_left M A (B ⊔ C)).trans_le (rel_anti_right M A le_sup_left))

theorem rel_sup_le_add (A A' B B' : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle M _ (A' ⊔ B) _).trans (add_le_add (rel_sup_le M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_sup_le M _ _ _

theorem rel_inf_le_add (A A' B B' : M.toSubmoduleModel.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle M _ (A' ⊓ B) _).trans (add_le_add (rel_inf_le M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_inf_le M _ _ _

theorem rel_map_eq_rel_comap (t : Matrix κ ι R) (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap2 t) := by rw [← M.rel_map, rel_sup_left]

theorem rel_map_le (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (rel_map_eq_rel_comap M t A _).trans_le (rel_anti_right M A (le_comap_map2 t B))

theorem rel_comap_le (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub κ) : M.rel (A.comap2 t) (B.comap2 t) ≤ M.rel A B :=
  (rel_map_eq_rel_comap M t _ B).ge.trans (rel_mono_left M (map_comap_le2 t A) B)

theorem rel_comap_selectionMatrix_equiv (e : κ ≃ ι) (A B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.comap2 (selectionMatrix R e)) (B.comap2 (selectionMatrix R e)) = M.rel A B := by
  have top : (⊤ : M.toSubmoduleModel.Sub ι).map (selectionMatrix R e) = ⊤ :=
    top_unique fun y _ => mem_map_reindex.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← rel_map_eq_rel_comap, map_comap_eq2, top, top_inf_eq]

theorem map_stack_projection {J : Type} [Fintype J] {N : SubmoduleModel.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.stack C).map (selectionMatrix R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => mem_map_reindex.trans ⟨fun ⟨x, hx, e⟩ => e ▸ mem_pi2.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, mem_pi2.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h : j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem

theorem mem_stack_inf_on_finset {J : Type} [Fintype J] [DecidableEq J] {N : SubmoduleModel.{u} R} {A B : J → N.Sub ι} {s : Finset J}
    {x} : x ∈ (Sub.stack fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.stack A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [mem_pi2, mem_pi2, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s <;> simp [h]

theorem rel_stack_inf_on_finset {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toSubmoduleModel.Sub ι) (s : Finset J) :
    M.rel (Sub.stack A) (Sub.stack fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using rel_self M _
  | insert j s hj ih =>
    have cut : (Sub.stack fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.stack fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).comap2 (selectionMatrix R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [mem_inf2, mem_stack_inf_on_finset, mem_stack_inf_on_finset, Finset.forall_mem_insert, mem_comap_reindex]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le : (Sub.stack fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.stack A :=
      fun x hx => (mem_stack_inf_on_finset.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.rel_refl, ← rel_map_eq_rel_comap, map_stack_projection, Finset.sum_insert hj, add_comm]
    simp [hj]

theorem rel_stack {J : Type} [Fintype J] (A B : J → M.toSubmoduleModel.Sub ι) :
    M.rel (Sub.stack A) (Sub.stack B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← rel_stack_inf_on_finset, ← M.rel_refl, ← pi_inf]
  simp

theorem rel_replicate (A B : M.toSubmoduleModel.Sub κ) : M.rel (A.rowProductSubmodule ι) (B.rowProductSubmodule ι) =
    Fintype.card ι * M.rel A B := by
  refine (rel_comap_selectionMatrix_equiv M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [rel_stack, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_pow (ι : Type) [Fintype ι] (U V : M.toSubmoduleModel.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have pow : ∀ X : M.toSubmoduleModel.Sub Unit, X.pow ι = (Sub.stack fun _ : ι =>
      X).comap2 (selectionMatrix R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [mem_step_iff_fixed, mem_comap_reindex, mem_pi2]; rfl
  rw [pow, pow, rel_comap_selectionMatrix_equiv, rel_stack, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_blockSum_bot (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) : M.rel (A.blockSum B) ⊥ =
    M.rel A ⊥ + M.rel B ⊥ := by
  have left : (A.blockSum B).map (selectionMatrix R Sum.inl) = A := Sub.ext fun y => mem_map_reindex.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right : ((⊥ : M.toSubmoduleModel.Sub ι).blockSum B).map (selectionMatrix R Sum.inr) = B := Sub.ext fun y => mem_map_reindex.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.toSubmoduleModel.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.blockSum B) ((⊥ : M.toSubmoduleModel.Sub ι).blockSum B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, rel_map_eq_rel_comap]
    refine rel_eq_of_inf_eq M ?_
    simp only [prod_eq_inf_comap]
    ac_rfl
  have h₂ : M.rel ((⊥ : M.toSubmoduleModel.Sub ι).blockSum B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, rel_map_eq_rel_comap]
    refine rel_eq_of_inf_eq M ?_
    rw [← prod_bot_bot, prod_inf_prod]
    simp only [prod_eq_inf_comap, inf_idem, comap_inf2, inf_assoc]
  rw [M.rel_add bot_le (prod_mono2 bot_le le_rfl), h₁, h₂]

theorem rel_map_eq_rel_comap_of_graph {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toSubmoduleModel.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B' : M.toSubmoduleModel.Sub ι}
    {A' B : M.toSubmoduleModel.Sub κ} (hA : A'.1 = A.1.map g) (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.comap2 (selectionMatrix R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) mem_comap_reindex
  have left : G.map (selectionMatrix R Sum.inl) = A := Sub.ext fun y => mem_map_reindex.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (selectionMatrix R Sum.inr) = A' := Sub.ext fun y => by
    rw [mem_map_reindex, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, rel_map_eq_rel_comap, rel_map_eq_rel_comap]
  refine rel_eq_of_inf_eq M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine mem_comap_reindex.trans (Iff.trans ?_ mem_comap_reindex.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]

theorem rel_endMatrixMap_eq_rel_endMatrixComap (t : Matrix κ ι M.toSubmoduleModel.endomorphismAlgebra) (A :
    M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.mapEndMatrix t) B = M.rel A (B.comapEndMatrix t) := by
  obtain ⟨Γ, hΓ, mem⟩ := exists_endMatrixAction_graph t
  exact rel_map_eq_rel_comap_of_graph M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

theorem rel_endMap_eq_rel_endComap (f : M.toSubmoduleModel.endomorphismAlgebra) (A B : M.toSubmoduleModel.Sub ι) :
    M.rel (A.mapEnd f) B = M.rel A (B.comapEnd f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := exists_endMatrixAction_graph (Matrix.diagonal fun _ : ι => f)
  have diag : endMatrixAction (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [endMatrixAction_apply, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact rel_map_eq_rel_comap_of_graph M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

end AuxiliaryTheory.MeasuredSystem2
