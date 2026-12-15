/- Reading edition
Builds product and subquotient submodule systems, identifying product subspaces with
componentwise families as a lattice isomorphism compatible with matrix maps, and
transporting homomorphisms and group actions to subquotients.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
import P.Auxiliary.S.SubquotientTransferLattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section ConeSection
variable {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

private def piSubmodule2 (ι : Type) (P : ∀ i, Submodule R (ι → V i)) : Submodule R (ι → ∀ i, V i) :=
  ⨅ i, (P i).comap ((LinearMap.proj i : (∀ i, V i) →ₗ[R] V i).compLeft ι)

private theorem mem_pi_submodule_iff2 {ι : Type} {P : ∀ i, Submodule R (ι → V i)} {x : ι → ∀ i, V i} :
    x ∈ piSubmodule2 ι P ↔ ∀ i, (fun k => x k i) ∈ P i := Submodule.mem_iInf _

private theorem piComap_inf {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    piSubmodule2 ι P ⊓ piSubmodule2 ι Q = piSubmodule2 ι fun i => P i ⊓ Q i := by
  ext x
  simp only [Submodule.mem_inf, mem_pi_submodule_iff2, forall_and]

private theorem piComap_sup {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    piSubmodule2 ι P ⊔ piSubmodule2 ι Q = piSubmodule2 ι fun i => P i ⊔ Q i := by
  refine le_antisymm (sup_le (iInf_mono fun i => Submodule.comap_mono le_sup_left)
    (iInf_mono fun i => Submodule.comap_mono le_sup_right)) fun x hx => ?_
  choose y hy z hz hyz using fun i => Submodule.mem_sup.1 (mem_pi_submodule_iff2.1 hx i)
  exact Submodule.mem_sup.2 ⟨fun k i => y i k, mem_pi_submodule_iff2.2 hy, fun k i => z i k, mem_pi_submodule_iff2.2 hz,
    funext fun k => funext fun i => congrFun (hyz i) k⟩

private theorem piComap_map_action {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (ι → V i)) :
    (piSubmodule2 ι P).map (act2 (∀ i, V i) t) = piSubmodule2 κ fun i => (P i).map (act2 (V i) t) := by
  ext x
  simp only [Submodule.mem_map, mem_pi_submodule_iff2]
  refine ⟨fun ⟨y, hy, e⟩ i => e ▸ ⟨_, hy i, (LinearGraph.coordinate_action_eq_apply t y i).symm⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun k i => y i k, hy, funext₂ fun k i =>
    (congrFun (LinearGraph.coordinate_action_eq_apply t (fun k i => y i k) i) k).trans (congrFun (hyx i) k)⟩

private theorem piComap_comap_action {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (κ → V i)) :
    (piSubmodule2 κ P).comap (act2 (∀ i, V i) t) = piSubmodule2 ι fun i => (P i).comap (act2 (V i) t) := by
  ext x
  simp only [Submodule.mem_comap, mem_pi_submodule_iff2]
  exact forall_congr' fun i => by rw [LinearGraph.coordinate_action_eq_apply]
end ConeSection

theorem pi_submodule_system_axioms {I : Type} (M : I → SubmoduleModel.{u} R) : IsSubmoduleSystem R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} := by
  have key : ∀ {ι : Type} {A : Submodule R (ι → ∀ i, (M i).W)},
      (∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1) ↔
        ∃ S : ∀ i, (M i).Sub ι, A = piSubmodule2 ι fun i => (S i).1 := fun {ι A} =>
    exists_congr fun S => ⟨fun h => Submodule.ext fun x => (h x).trans mem_pi_submodule_iff2.symm,
      fun h x => h ▸ mem_pi_submodule_iff2⟩
  refine ⟨fun ι _ => key.2 ⟨fun _ => ⊥, ?_⟩, fun hA hB => ?_, fun hA hB => ?_, fun t _ hA => ?_,
    fun t _ hB => ?_⟩
  · ext x
    simp [mem_pi_submodule_iff2, funext_iff, forall_comm (α := ι)]
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊓ T, piComap_inf _ _⟩
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊔ T, piComap_sup _ _⟩
  · obtain ⟨S, rfl⟩ := key.1 hA
    exact key.2 ⟨fun i => (S i).map t, piComap_map_action t _⟩
  · obtain ⟨S, rfl⟩ := key.1 hB
    exact key.2 ⟨fun i => (S i).comap2 t, piComap_comap_action t _⟩
def stack {I : Type} (M : I → SubmoduleModel.{u} R) : SubmoduleModel.{u} R := of_dist_le2 (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (pi_submodule_system_axioms M)
def quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
private theorem mem_quotientLiftSet_iff (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) {x : ι × κ → M.W} :
    x ∈ quotientLiftSet A B S ↔ x ∈ LinearGraph.four_point_height_bound (LinearGraph.flattenSubmodule A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S := by
  refine ⟨fun ⟨h, hs⟩ => ⟨fun i => ⟨_, h i⟩, hs, rfl⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨fun i => (y i).2, hy⟩
omit [Fintype κ] in
theorem add_mem_quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ quotientLiftSet A B S) (hy : y ∈ quotientLiftSet A B S) : x + y ∈ quotientLiftSet A B S :=
  (mem_quotientLiftSet_iff A B S).2 (add_mem ((mem_quotientLiftSet_iff A B S).1 hx) ((mem_quotientLiftSet_iff A B S).1 hy))
omit [Fintype κ] in
theorem zero_mem_quotientLiftSet (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ quotientLiftSet A B S := (mem_quotientLiftSet_iff A B S).2 (zero_mem _)
omit [Fintype κ] in
theorem smul_mem_quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ quotientLiftSet A B S) : c • x ∈ quotientLiftSet A B S :=
  (mem_quotientLiftSet_iff A B S).2 (Submodule.smul_mem _ c ((mem_quotientLiftSet_iff A B S).1 hx))
def quotientLift (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := quotientLiftSet A B S
  add_mem' := add_mem_quotientLiftSet A B S
  zero_mem' := zero_mem_quotientLiftSet A B S
  smul_mem' := smul_mem_quotientLiftSet A B S
def Sub.rowProductSubmodule (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) :=
  (Sub.stack fun _ : ι => A).comap2 (selectionMatrix R Prod.swap)
theorem Sub.mem_product_iff {A : M.Sub κ} {x} : x ∈ (A.rowProductSubmodule ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  by simp only [Sub.rowProductSubmodule, Sub.mem_comap_reindex, Sub.mem_pi2, Function.comp_apply, Prod.swap_prod_mk]
section SubmoduleQuotients
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem quotientLift_eq_comap (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B S = LinearGraph.four_point_height_bound (LinearGraph.flattenSubmodule A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  SetLike.ext fun _ => mem_quotientLiftSet_iff A B S
omit [Fintype κ] in
private theorem mkQ_compLeft_surjective (ι : Type) :
    Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  LinearGraph.comp_left_surjective (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem quotientLift_le_iff {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    quotientLift A B S ≤ quotientLift A B T ↔ S ≤ T := by
  rw [quotientLift_eq_comap, quotientLift_eq_comap]
  exact LinearGraph.graded_lift_le_iff (LinearGraph.flatten_submodule_injective _) (mkQ_compLeft_surjective A B ι)
omit [Fintype κ] in
private theorem quotientLift_inf (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S ⊓ T) = quotientLift A B S ⊓ quotientLift A B T := by
  simp only [quotientLift_eq_comap]
  exact LinearGraph.above_inf (LinearGraph.flatten_submodule_injective _) S T
omit [Fintype κ] in
private theorem quotientLift_sup (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S ⊔ T) = quotientLift A B S ⊔ quotientLift A B T := by
  simp only [quotientLift_eq_comap]
  exact LinearGraph.above_sup (mkQ_compLeft_surjective A B ι) S T
private theorem quotientLift_top [Fintype ι] :
    quotientLift A B (ι := ι) ⊤ = (A.rowProductSubmodule ι).1 :=
  SetLike.ext fun _ => (Sub.mem_product_iff.trans ⟨fun h => ⟨h, Submodule.mem_top⟩, fun ⟨h, _⟩ => h⟩).symm
private theorem quotientLift_bot [Fintype ι] (hBA : B ≤ A) :
    quotientLift A B (ι := ι) ⊥ = (B.rowProductSubmodule ι).1 :=
  SetLike.ext fun _ => (Sub.mem_product_iff.trans ⟨fun h => ⟨fun i => Sub.le_iff_pointwise.1 hBA (h i),
    by simpa [funext_iff] using h⟩,
    fun ⟨_, hs⟩ i => by simpa using congrFun ((Submodule.mem_bot R).1 hs) i⟩).symm
open Classical in
private theorem quotientLift_map [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S.map (act2 _ t)) =
      (quotientLift A B S).map (act2 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔
        quotientLift A B ⊥ := by
  simp only [quotientLift_eq_comap]
  exact LinearGraph.interval_lift_map (mkQ_compLeft_surjective A B ι) (LinearGraph.arithmetic_action_comp_left _ t)
    (LinearGraph.kronecker_action_flatten A.1 t) S
open Classical in
private theorem quotientLift_comap [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S.comap (act2 _ t)) =
      (quotientLift A B S).comap (act2 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓
        quotientLift A B ⊤ := by
  simp only [quotientLift_eq_comap]
  exact LinearGraph.interval_lift_comap (LinearGraph.flatten_submodule_injective _) (LinearGraph.arithmetic_action_comp_left _ t)
    (LinearGraph.kronecker_action_flatten A.1 t) S
omit [Fintype κ] in
private theorem exists_quotientLift_eq (X : Submodule R (ι × κ → M.W)) :
    ∃ S, quotientLift A B S = X ⊓ quotientLift A B ⊤ ⊔ quotientLift A B ⊥ := by
  refine ⟨(X.comap (LinearGraph.flattenSubmodule A.1 ι)).map ((B.1.comap A.1.subtype).mkQ.compLeft ι), ?_⟩
  simp only [quotientLift_eq_comap]
  exact LinearGraph.above_map_comap_eq_inf_sup X
end SubmoduleQuotients
theorem isSubmoduleSystem_quotient (A B : M.Sub κ) (hBA : B ≤ A) : IsSubmoduleSystem R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | quotientLift A B S ∈ M.D (ι × κ)} := by
  have hbot : ∀ (ι : Type) [Fintype ι],
      quotientLift A B (⊥ : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) ∈ M.D (ι × κ) :=
    fun ι _ => quotientLift_bot A B (ι := ι) hBA ▸ (B.rowProductSubmodule ι).2
  refine ⟨hbot, fun hS hT => ?_, fun hS hT => ?_, fun _ _ hS => ?_, fun _ _ hS => ?_⟩
  · simpa only [Set.mem_ofPred_eq, quotientLift_inf] using M.inf_mem hS hT
  · simpa only [Set.mem_ofPred_eq, quotientLift_sup] using M.sup_mem hS hT
  · simpa only [Set.mem_ofPred_eq, quotientLift_map] using M.sup_mem (M.map_mem _ hS) (hbot _)
  · simpa only [Set.mem_ofPred_eq, quotientLift_comap, quotientLift_top A B] using
      M.inf_mem (M.closedUnderReindexing _ hS) (A.rowProductSubmodule _).2
def exists_lattice_matrix_factorization (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleModel.{u} R :=
  of_dist_le2 (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | quotientLift A B S ∈ M.D (ι × κ)}) (isSubmoduleSystem_quotient A B hBA)
def piSub {I : Type} {M : I → SubmoduleModel.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (stack M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section SubmoduleFamilies
variable {I : Type} {N : I → SubmoduleModel.{u} R}
omit [Fintype ι] in
theorem mem_piSub {S : ∀ i, (N i).Sub ι} {x} :
    x ∈ (piSub S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := mem_pi_submodule_iff2
omit [Fintype ι] in
private theorem exists_pi_witness (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (piSub S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => mem_piSub.trans ⟨fun h => by simpa using h i,
    fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj <;> simp [*]
  exact zero_mem _
def piComponent (A : (stack N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem piSub_piComponent (A : (stack N).Sub ι) : piSub (piComponent A) = A :=
  Sub.ext fun x => mem_piSub.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem piSub_bijective : Function.Bijective (piSub : (∀ i, (N i).Sub ι) → (stack N).Sub ι) :=
  ⟨fun S T h => funext fun i => Sub.ext fun x =>
    (exists_pi_witness i x).elim fun _ hy => by rw [← hy S, ← hy T, h],
    fun A => ⟨_, piSub_piComponent A⟩⟩
theorem piSub_le_iff {S T : ∀ i, (N i).Sub ι} : piSub S ≤ piSub T ↔ S ≤ T :=
  ⟨fun h i => Sub.le_iff_pointwise.2 fun x hx =>
    (exists_pi_witness i x).elim fun _ hy => (hy T).1 (Sub.le_iff_pointwise.1 h ((hy S).2 hx)),
    fun h => Sub.le_iff_pointwise.2 fun _ hy => mem_piSub.2 fun i => Sub.le_iff_pointwise.1 (h i) (mem_piSub.1 hy i)⟩
private def piSubOrderIso : (∀ i, (N i).Sub ι) ≃o (stack N).Sub ι :=
  ⟨Equiv.ofBijective piSub piSub_bijective, piSub_le_iff⟩
theorem piSub_inf (S T : ∀ i, (N i).Sub ι) : piSub (S ⊓ T) = piSub S ⊓ piSub T :=
  piSubOrderIso.map_inf S T
theorem piSub_sup (S T : ∀ i, (N i).Sub ι) : piSub (S ⊔ T) = piSub S ⊔ piSub T :=
  piSubOrderIso.map_sup S T
theorem piSub_top : piSub (⊤ : ∀ i, (N i).Sub ι) = ⊤ := piSubOrderIso.map_top
theorem piSub_bot : piSub (⊥ : ∀ i, (N i).Sub ι) = ⊥ := piSubOrderIso.map_bot
theorem piSub_map (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) :
    piSub (fun i => (S i).map t) = (piSub S).map t :=
  Subtype.ext (piComap_map_action t fun i => (S i).1).symm
theorem piSub_comap (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    piSub (fun i => (S i).comap2 t) = (piSub S).comap2 t :=
  Subtype.ext (piComap_comap_action t fun i => (S i).1).symm
omit [Fintype ι] in
theorem piComponent_piSub (S : ∀ i, (N i).Sub ι) : piComponent (piSub S) = S :=
  piSub_bijective.1 (piSub_piComponent _)
def Hom.piLift2 (φ : ∀ i, M.Hom (N i)) : M.Hom (stack N) where
  app ι _ :=
    { toFun A := piSub fun i => (φ i).app ι A
      map_sup' A B := (congrArg piSub (funext fun _ => map_sup _ A B)).trans (piSub_sup _ _)
      map_inf' A B := (congrArg piSub (funext fun _ => map_inf _ A B)).trans (piSub_inf _ _)
      map_top' := (congrArg piSub (funext fun _ => map_top _)).trans piSub_top
      map_bot' := (congrArg piSub (funext fun _ => map_bot _)).trans piSub_bot }
  mapComm t A := (congrArg piSub (funext fun i => (φ i).mapComm t A)).trans (piSub_map t _)
  comapComm t A := (congrArg piSub (funext fun i => (φ i).comapComm t A)).trans (piSub_comap t _)
theorem Hom.piLift_app (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) :
    (Hom.piLift2 φ).app ι A = piSub fun i => (φ i).app ι A := rfl
omit [Fintype ι] in
private theorem piComponent_eq_of_piSub_eq {A : (stack N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : piSub S = A) :
    piComponent A = S := h ▸ piComponent_piSub S
private def piComponentHom (i : I) (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((stack N).Sub ι) ((N i).Sub ι) where
  toFun A := piComponent A i
  map_sup' A B := congrFun (piComponent_eq_of_piSub_eq (S := piComponent A ⊔ piComponent B)
    (by rw [piSub_sup, piSub_piComponent, piSub_piComponent])) i
  map_inf' A B := congrFun (piComponent_eq_of_piSub_eq (S := piComponent A ⊓ piComponent B)
    (by rw [piSub_inf, piSub_piComponent, piSub_piComponent])) i
  map_top' := congrFun (piComponent_eq_of_piSub_eq (S := ⊤) piSub_top) i
  map_bot' := congrFun (piComponent_eq_of_piSub_eq (S := ⊥) piSub_bot) i
theorem exists_projection_hom (i : I) :
    ∃ φ : (stack N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (piSub S) = S i :=
  ⟨⟨fun ι _ => piComponentHom i ι,
    fun t A => congrFun (piComponent_eq_of_piSub_eq (S := fun i => (piComponent A i).map t)
      (by rw [piSub_map, piSub_piComponent])) i,
    fun t B => congrFun (piComponent_eq_of_piSub_eq (S := fun i => (piComponent B i).comap2 t)
      (by rw [piSub_comap, piSub_piComponent])) i⟩, fun _ _ S => congrFun (piComponent_piSub S) i⟩
end SubmoduleFamilies
section SubmoduleSequence
variable {A B : M.Sub κ} {hBA : B ≤ A}
def quotientEmbed (S : (exists_lattice_matrix_factorization A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨quotientLift A B S.1, S.2⟩
theorem quotientEmbed_le_iff {S T : (exists_lattice_matrix_factorization A B hBA).Sub ι} : quotientEmbed S ≤ quotientEmbed T ↔ S ≤ T :=
  Sub.le_iff_pointwise.trans ((quotientLift_le_iff A B).trans Sub.le_iff_pointwise.symm)
theorem quotientEmbed_inf (S T : (exists_lattice_matrix_factorization A B hBA).Sub ι) : quotientEmbed (S ⊓ T) = quotientEmbed S ⊓ quotientEmbed T :=
  Subtype.ext (quotientLift_inf A B S.1 T.1)
theorem quotientEmbed_sup (S T : (exists_lattice_matrix_factorization A B hBA).Sub ι) : quotientEmbed (S ⊔ T) = quotientEmbed S ⊔ quotientEmbed T :=
  Subtype.ext (quotientLift_sup A B S.1 T.1)
theorem quotientEmbed_top : quotientEmbed (⊤ : (exists_lattice_matrix_factorization A B hBA).Sub ι) = A.rowProductSubmodule ι := Subtype.ext (quotientLift_top A B)
theorem quotientEmbed_bot : quotientEmbed (⊥ : (exists_lattice_matrix_factorization A B hBA).Sub ι) = B.rowProductSubmodule ι := Subtype.ext (quotientLift_bot A B hBA)
open Classical in
theorem quotientEmbed_map {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (exists_lattice_matrix_factorization A B hBA).Sub ι) :
    quotientEmbed (S.map t) =
      (quotientEmbed S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.rowProductSubmodule ι' :=
  Subtype.ext ((quotientLift_map A B t S.1).trans (congrArg (_ ⊔ ·) (quotientLift_bot A B hBA)))
open Classical in
theorem quotientEmbed_comap {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (exists_lattice_matrix_factorization A B hBA).Sub ι') :
    quotientEmbed (S.comap2 t) =
      (quotientEmbed S).comap2 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.rowProductSubmodule ι :=
  Subtype.ext ((quotientLift_comap A B t S.1).trans (congrArg (_ ⊓ ·) (quotientLift_top A B)))
theorem exists_quotientEmbed_eq (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (exists_lattice_matrix_factorization A B hBA).Sub ι, quotientEmbed S = X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι := by
  obtain ⟨S, hS⟩ := exists_quotientLift_eq A B X.1
  rw [quotientLift_top A B, quotientLift_bot A B hBA] at hS
  exact ⟨⟨S, show quotientLift A B S ∈ M.D (ι × κ) by rw [hS]; exact (X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι).2⟩,
    Subtype.ext hS⟩
def quotientOf (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (exists_lattice_matrix_factorization A B hBA).Sub ι := (exists_quotientEmbed_eq hBA X).choose
theorem quotientEmbed_quotientOf (X : M.Sub (ι × κ)) : quotientEmbed (quotientOf hBA X) = X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι :=
  (exists_quotientEmbed_eq hBA X).choose_spec
private theorem quotientEmbed_injective : Function.Injective (quotientEmbed : (exists_lattice_matrix_factorization A B hBA).Sub ι → _) :=
  fun _ _ h => le_antisymm (quotientEmbed_le_iff.1 h.le) (quotientEmbed_le_iff.1 h.ge)
theorem quotientOf_mono {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : quotientOf hBA X ≤ quotientOf hBA Y :=
  quotientEmbed_le_iff.1 (by simpa only [quotientEmbed_quotientOf] using sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.app_replicate {N : SubmoduleModel.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.rowProductSubmodule ι) = (φ.app κ A).rowProductSubmodule ι := by
  simp only [Sub.rowProductSubmodule, Hom.comapComm, Hom.app_pi]
private theorem quotientEmbed_quotientOf_app {N : SubmoduleModel.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (exists_lattice_matrix_factorization A B hBA).Sub ι) :
    quotientEmbed (quotientOf h' (φ.app _ (quotientEmbed S))) = φ.app _ (quotientEmbed S) := by
  subst hA hB
  rw [quotientEmbed_quotientOf, ← Hom.app_replicate, ← Hom.app_replicate, ← quotientEmbed_top (hBA := hBA),
    ← quotientEmbed_bot (hBA := hBA), inf_eq_left.2 (φ.mono (quotientEmbed_le_iff.2 le_top)),
    sup_eq_left.2 (φ.mono (quotientEmbed_le_iff.2 bot_le))]
private def quotientMapHom {N : SubmoduleModel.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((exists_lattice_matrix_factorization A B hBA).Sub ι) ((exists_lattice_matrix_factorization A' B' h').Sub ι) where
  toFun S := quotientOf h' (φ.app _ (quotientEmbed S))
  map_sup' S T := quotientEmbed_injective (by simp only [↓quotientEmbed_quotientOf_app φ hA hB h', quotientEmbed_sup,
    Hom.app_sup])
  map_inf' S T := quotientEmbed_injective (by simp only [↓quotientEmbed_quotientOf_app φ hA hB h', quotientEmbed_inf,
    Hom.app_inf])
  map_top' := quotientEmbed_injective (by simp only [↓quotientEmbed_quotientOf_app φ hA hB h', quotientEmbed_top,
    Hom.app_replicate, hA])
  map_bot' := quotientEmbed_injective (by simp only [↓quotientEmbed_quotientOf_app φ hA hB h', quotientEmbed_bot,
    Hom.app_replicate, hB])
private theorem quotientEmbed_quotientMapHom {N : SubmoduleModel.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (exists_lattice_matrix_factorization A B hBA).Sub ι) :
    quotientEmbed (quotientMapHom φ hA hB h' ι S) = φ.app _ (quotientEmbed S) := quotientEmbed_quotientOf_app φ hA hB h' S
private def quotientHom {N : SubmoduleModel.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : (exists_lattice_matrix_factorization A B hBA).Hom (exists_lattice_matrix_factorization A' B' h') where
  app ι _ := quotientMapHom φ hA hB h' ι
  mapComm t S := quotientEmbed_injective (by
    simp only [quotientEmbed_quotientMapHom, quotientEmbed_map, Hom.app_sup, Hom.mapComm, Hom.app_replicate, hB])
  comapComm t S := quotientEmbed_injective (by
    simp only [quotientEmbed_quotientMapHom, quotientEmbed_comap, Hom.app_inf, Hom.comapComm, Hom.app_replicate, hA])
theorem Hom.exists_quotient_lift {N : SubmoduleModel.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') :
    ∃ ψ : (exists_lattice_matrix_factorization A B hBA).Hom (exists_lattice_matrix_factorization A' B' h'),
      ∀ ι [Fintype ι] S, quotientEmbed (ψ.app ι S) = φ.app _ (quotientEmbed S) :=
  ⟨quotientHom φ hA hB h', fun _ _ S => quotientEmbed_quotientOf_app φ hA hB h' S⟩
theorem GroupAction2.exists_quotient_lift {G : Type} [Group G] (a : GroupAction2 G M) (hBA : B ≤ A)
    (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : GroupAction2 G (exists_lattice_matrix_factorization A B hBA),
      ∀ g ι [Fintype ι] S, quotientEmbed ((b.hom g).app ι S) = (a.hom g).app _ (quotientEmbed S) :=
  ⟨⟨fun g => quotientHom (a.hom g) (hA g) (hB g) hBA,
    fun ι _ S => quotientEmbed_injective ((quotientEmbed_quotientOf_app _ (hA 1) (hB 1) hBA S).trans (by rw [a.one])),
    fun g h ι _ S => quotientEmbed_injective (by simp only [quotientHom, quotientEmbed_quotientMapHom, a.mul])⟩,
    fun g _ _ S => quotientEmbed_quotientOf_app (a.hom g) (hA g) (hB g) hBA S⟩
end SubmoduleSequence
theorem Hom.exists_pi_hom_map {I : Type} {N N' : I → SubmoduleModel.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (stack N).Hom (stack N'),
      ∀ ι [Fintype ι] S, Φ.app ι (piSub S) = piSub fun i => (φ i).app ι (S i) := by
  choose p hp using fun i => exists_projection_hom (N := N) i
  exact ⟨Hom.piLift2 fun i => (φ i).comp (p i), fun ι _ S => by
    simp only [Hom.piLift_app, Hom.comp_app2, hp]⟩
end SubmoduleModel

end AuxiliaryTheory
