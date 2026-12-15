/- Reading edition
Constructs product systems over an index family and subquotient systems between nested
subobjects, establishing lattice embeddings preserving maps and comaps, and lifting
homomorphisms and group actions to both constructions.
-/

module

public import P.Auxiliary.S.SubmoduleLatticesAndMatrixActions
import P.Auxiliary.S.SubmoduleLiftsAndCoordinateActions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem isSubmoduleSystem_pi {I : Type} (M : I → SubmoduleModel.{u} R) : IsSubmoduleSystem R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (SubmoduleGraphs.coordinate_action_eq_apply t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((SubmoduleGraphs.coordinate_action_eq_apply t (fun k i => y i k) i).trans (e i)) k⟩
  closedUnderReindexing := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).comap2 t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [SubmoduleGraphs.coordinate_action_eq_apply, Sub.mem_comap2]
def stack {I : Type} (M : I → SubmoduleModel.{u} R) : SubmoduleModel.{u} R := of_dist_le2 (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (isSubmoduleSystem_pi M)
def quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem add_mem_quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ quotientLiftSet A B S) (hy : y ∈ quotientLiftSet A B S) : x + y ∈ quotientLiftSet A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem zero_mem_quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ quotientLiftSet A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem smul_mem_quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ quotientLiftSet A B S) : c • x ∈ quotientLiftSet A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def quotientLift (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := quotientLiftSet A B S
  add_mem' := add_mem_quotientLiftSet A B S
  zero_mem' := zero_mem_quotientLiftSet A B S
  smul_mem' := smul_mem_quotientLiftSet A B S
section SubmoduleQuotients
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem quotientLift_eq_comap (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B S = SubmoduleGraphs.four_point_height_bound (SubmoduleGraphs.flattenSubmodule A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem mkQ_compLeft_surjective (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  SubmoduleGraphs.comp_left_surjective (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem quotientLift_le_iff {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    quotientLift A B S ≤ quotientLift A B T ↔ S ≤ T := by
  rw [quotientLift_eq_comap, quotientLift_eq_comap, SubmoduleGraphs.graded_lift_le_iff (SubmoduleGraphs.flatten_submodule_injective _) (mkQ_compLeft_surjective A B ι)]
omit [Fintype κ] in
private theorem quotientLift_inf (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S ⊓ T) = quotientLift A B S ⊓ quotientLift A B T := by
  rw [quotientLift_eq_comap, quotientLift_eq_comap, quotientLift_eq_comap, SubmoduleGraphs.above_inf (SubmoduleGraphs.flatten_submodule_injective _)]
omit [Fintype κ] in
private theorem quotientLift_sup (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S ⊔ T) = quotientLift A B S ⊔ quotientLift A B T := by
  simp only [quotientLift_eq_comap, SubmoduleGraphs.above_sup (mkQ_compLeft_surjective A B ι)]
omit [Fintype κ] in
private theorem mem_quotientLift_top {x : ι × κ → M.W} : x ∈ quotientLift A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem mem_quotientLift_bot (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ quotientLift A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem mem_product_iff [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.stack fun _ : ι => A).comap2 (selectionMatrix R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.mem_comap_reindex.trans Sub.mem_pi2
private theorem quotientLift_top [Fintype ι] :
    quotientLift A B (ι := ι) ⊤ = ((Sub.stack fun _ : ι => A).comap2 (selectionMatrix R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_quotientLift_top A B).trans (mem_product_iff A).symm
private theorem quotientLift_bot [Fintype ι] (hBA : B ≤ A) :
    quotientLift A B (ι := ι) ⊥ = ((Sub.stack fun _ : ι => B).comap2 (selectionMatrix R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_quotientLift_bot A B hBA).trans (mem_product_iff B).symm
open Classical in
private theorem quotientLift_map [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S.map (act2 _ t)) =
      (quotientLift A B S).map (act2 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ quotientLift A B ⊥ := by
  simp only [quotientLift_eq_comap]
  exact SubmoduleGraphs.interval_lift_map (mkQ_compLeft_surjective A B ι) (SubmoduleGraphs.arithmetic_action_comp_left _ t) (SubmoduleGraphs.kronecker_action_flatten _ t) S
open Classical in
private theorem quotientLift_comap [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S.comap (act2 _ t)) =
      (quotientLift A B S).comap (act2 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ quotientLift A B ⊤ := by
  simp only [quotientLift_eq_comap]
  exact SubmoduleGraphs.interval_lift_comap (SubmoduleGraphs.flatten_submodule_injective _) (SubmoduleGraphs.arithmetic_action_comp_left _ t) (SubmoduleGraphs.kronecker_action_flatten _ t) S
omit [Fintype κ] in
private theorem exists_quotientLift_eq (X : Submodule R (ι × κ → M.W)) :
    ∃ S, quotientLift A B S = X ⊓ quotientLift A B ⊤ ⊔ quotientLift A B ⊥ := by
  simp only [quotientLift_eq_comap]
  exact ⟨_, SubmoduleGraphs.above_map_comap_eq_inf_sup X⟩
end SubmoduleQuotients
theorem isSubmoduleSystem_quotient (A B : M.Sub κ) (hBA : B ≤ A) : IsSubmoduleSystem R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | quotientLift A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], quotientLift A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [quotientLift_top]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], quotientLift A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [quotientLift_bot A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact quotientLift_inf A B _ _ ▸ M.inf_mem hS hT
  · exact quotientLift_sup A B _ _ ▸ M.sup_mem hS hT
  · exact quotientLift_map A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact quotientLift_comap A B t _ ▸ M.inf_mem (M.closedUnderReindexing _ hS) (top _)
def exists_lattice_matrix_factorization (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleModel.{u} R :=
  of_dist_le2 (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | quotientLift A B S ∈ M.D (ι × κ)}) (isSubmoduleSystem_quotient A B hBA)
def piSub {I : Type} {M : I → SubmoduleModel.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (stack M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section SubmoduleFamilies
variable {I : Type} {N : I → SubmoduleModel.{u} R}
omit [Fintype ι] in
theorem mem_piSub {S : ∀ i, (N i).Sub ι} {x} : x ∈ (piSub S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem exists_pi_witness (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (piSub S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => mem_piSub.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem piSub_bijective : Function.Bijective (piSub : (∀ i, (N i).Sub ι) → (stack N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => mem_piSub.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := exists_pi_witness i x
  rw [← hy, ← hy, e]
theorem piSub_le_iff {S T : ∀ i, (N i).Sub ι} : piSub S ≤ piSub T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => mem_piSub.2 fun i => h i (mem_piSub.1 hx i)⟩
  obtain ⟨y, hy⟩ := exists_pi_witness i x
  exact (hy T).1 (h ((hy S).2 hx))
private def piSubOrderIso : (∀ i, (N i).Sub ι) ≃o (stack N).Sub ι := ⟨Equiv.ofBijective piSub piSub_bijective, piSub_le_iff⟩
theorem piSub_inf (S T : ∀ i, (N i).Sub ι) : piSub (S ⊓ T) = piSub S ⊓ piSub T := piSubOrderIso.map_inf S T
theorem piSub_sup (S T : ∀ i, (N i).Sub ι) : piSub (S ⊔ T) = piSub S ⊔ piSub T := piSubOrderIso.map_sup S T
theorem piSub_top : piSub (⊤ : ∀ i, (N i).Sub ι) = ⊤ := piSubOrderIso.map_top
theorem piSub_bot : piSub (⊥ : ∀ i, (N i).Sub ι) = ⊥ := piSubOrderIso.map_bot
theorem piSub_map (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : piSub (fun i => (S i).map t) = (piSub S).map t := by
  refine Sub.ext fun x => mem_piSub.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, mem_piSub.2 hy,
      funext fun k => funext fun i => congrFun ((SubmoduleGraphs.coordinate_action_eq_apply t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, mem_piSub.1 hy i, (SubmoduleGraphs.coordinate_action_eq_apply t y i).symm⟩
theorem piSub_comap (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    piSub (fun i => (S i).comap2 t) = (piSub S).comap2 t :=
  Sub.ext fun x => mem_piSub.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (SubmoduleGraphs.coordinate_action_eq_apply t x i).symm)).trans (Sub.mem_comap2.trans mem_piSub).symm
def piComponent (A : (stack N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem piSub_piComponent (A : (stack N).Sub ι) : piSub (piComponent A) = A :=
  Sub.ext fun x => mem_piSub.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem piComponent_piSub (S : ∀ i, (N i).Sub ι) : piComponent (piSub S) = S := piSub_bijective.1 (piSub_piComponent _)
def Hom.piLift2 (φ : ∀ i, M.Hom (N i)) : M.Hom (stack N) where
  app ι _ :=
    { toFun A := piSub fun i => (φ i).app ι A
      map_sup' A B := by rw [← piSub_sup]; congr; funext i; exact (φ i).app_sup A B
      map_inf' A B := by rw [← piSub_inf]; congr; funext i; exact (φ i).app_inf A B
      map_top' := by rw [← piSub_top]; congr; funext i; exact (φ i).app_top
      map_bot' := by rw [← piSub_bot]; congr; funext i; exact (φ i).app_bot }
  mapComm t A := (congrArg piSub (funext fun i => (φ i).mapComm t A)).trans (piSub_map t _)
  comapComm t A := (congrArg piSub (funext fun i => (φ i).comapComm t A)).trans (piSub_comap t _)
theorem Hom.piLift_app (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.piLift2 φ).app ι A = piSub fun i => (φ i).app ι A := rfl
theorem exists_projection_hom (i : I) : ∃ φ : (stack N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (piSub S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => piComponent A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (piComponent_piSub S) i⟩
  · rw [← piSub_piComponent A, ← piSub_piComponent B, ← piSub_sup]
    simp only [piComponent_piSub, Pi.sup_apply]
  · rw [← piSub_piComponent A, ← piSub_piComponent B, ← piSub_inf]
    simp only [piComponent_piSub, Pi.inf_apply]
  · rw [← piSub_top]
    exact congrFun (piComponent_piSub _) i
  · rw [← piSub_bot]
    exact congrFun (piComponent_piSub _) i
  · change piComponent (A.map t) i = (piComponent A i).map t
    rw [← piSub_piComponent A, ← piSub_map, piComponent_piSub, piComponent_piSub]
  · change piComponent (A.comap2 t) i = (piComponent A i).comap2 t
    rw [← piSub_piComponent A, ← piSub_comap, piComponent_piSub, piComponent_piSub]
end SubmoduleFamilies
section SubmoduleSequence
variable {A B : M.Sub κ} {hBA : B ≤ A}
def quotientEmbed (S : (exists_lattice_matrix_factorization A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨quotientLift A B S.1, S.2⟩
def Sub.importedIteratedJumpAckermannBound (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.stack fun _ : ι => A).comap2 (selectionMatrix R Prod.swap)
theorem Sub.mem_product_iff {A : M.Sub κ} {x} : x ∈ (A.importedIteratedJumpAckermannBound ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.mem_comap_reindex.trans Sub.mem_pi2
theorem quotientEmbed_le_iff {S T : (exists_lattice_matrix_factorization A B hBA).Sub ι} : quotientEmbed S ≤ quotientEmbed T ↔ S ≤ T := quotientLift_le_iff A B
theorem quotientEmbed_inf (S T : (exists_lattice_matrix_factorization A B hBA).Sub ι) : quotientEmbed (S ⊓ T) = quotientEmbed S ⊓ quotientEmbed T :=
  Subtype.ext (quotientLift_inf A B S.1 T.1)
theorem quotientEmbed_sup (S T : (exists_lattice_matrix_factorization A B hBA).Sub ι) : quotientEmbed (S ⊔ T) = quotientEmbed S ⊔ quotientEmbed T :=
  Subtype.ext (quotientLift_sup A B S.1 T.1)
theorem quotientEmbed_top : quotientEmbed (⊤ : (exists_lattice_matrix_factorization A B hBA).Sub ι) = A.importedIteratedJumpAckermannBound ι := Subtype.ext (quotientLift_top A B)
theorem quotientEmbed_bot : quotientEmbed (⊥ : (exists_lattice_matrix_factorization A B hBA).Sub ι) = B.importedIteratedJumpAckermannBound ι := Subtype.ext (quotientLift_bot A B hBA)
open Classical in
theorem quotientEmbed_map {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (exists_lattice_matrix_factorization A B hBA).Sub ι) :
    quotientEmbed (S.map t) = (quotientEmbed S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.importedIteratedJumpAckermannBound ι' :=
  Subtype.ext ((quotientLift_map A B t S.1).trans (congrArg _ (quotientLift_bot A B hBA)))
open Classical in
theorem quotientEmbed_comap {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (exists_lattice_matrix_factorization A B hBA).Sub ι') :
    quotientEmbed (S.comap2 t) = (quotientEmbed S).comap2 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.importedIteratedJumpAckermannBound ι :=
  Subtype.ext ((quotientLift_comap A B t S.1).trans (congrArg _ (quotientLift_top A B)))
theorem exists_quotientEmbed_eq (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (exists_lattice_matrix_factorization A B hBA).Sub ι, quotientEmbed S = X ⊓ A.importedIteratedJumpAckermannBound ι ⊔ B.importedIteratedJumpAckermannBound ι := by
  obtain ⟨S, hS⟩ := exists_quotientLift_eq A B X.1
  rw [quotientLift_top, quotientLift_bot A B hBA] at hS
  have mem : quotientLift A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.importedIteratedJumpAckermannBound ι ⊔ B.importedIteratedJumpAckermannBound ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def quotientOf (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (exists_lattice_matrix_factorization A B hBA).Sub ι := (exists_quotientEmbed_eq hBA X).choose
theorem quotientEmbed_quotientOf (X : M.Sub (ι × κ)) : quotientEmbed (quotientOf hBA X) = X ⊓ A.importedIteratedJumpAckermannBound ι ⊔ B.importedIteratedJumpAckermannBound ι :=
  (exists_quotientEmbed_eq hBA X).choose_spec
private theorem quotientEmbed_injective : Function.Injective (quotientEmbed : (exists_lattice_matrix_factorization A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (quotientEmbed_le_iff.1 e.le) (quotientEmbed_le_iff.1 e.ge)
private theorem quotientEmbed_quotientOf_of_between {X : M.Sub (ι × κ)} (hB : B.importedIteratedJumpAckermannBound ι ≤ X) (hA : X ≤ A.importedIteratedJumpAckermannBound ι) :
    quotientEmbed (quotientOf hBA X) = X := by rw [quotientEmbed_quotientOf, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem replicate_le_quotientEmbed (S : (exists_lattice_matrix_factorization A B hBA).Sub ι) : B.importedIteratedJumpAckermannBound ι ≤ quotientEmbed S :=
  quotientEmbed_bot.ge.trans (quotientEmbed_le_iff.2 bot_le)
private theorem quotientEmbed_le_replicate (S : (exists_lattice_matrix_factorization A B hBA).Sub ι) : quotientEmbed S ≤ A.importedIteratedJumpAckermannBound ι :=
  (quotientEmbed_le_iff.2 le_top).trans quotientEmbed_top.le
theorem quotientOf_mono {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : quotientOf hBA X ≤ quotientOf hBA Y :=
  quotientEmbed_le_iff.1 (by rw [quotientEmbed_quotientOf, quotientEmbed_quotientOf]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.app_replicate {N : SubmoduleModel.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.importedIteratedJumpAckermannBound ι) = (φ.app κ A).importedIteratedJumpAckermannBound ι := by rw [Sub.importedIteratedJumpAckermannBound, φ.comapComm, φ.app_pi, Sub.importedIteratedJumpAckermannBound]
theorem Hom.exists_quotient_lift {N : SubmoduleModel.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (exists_lattice_matrix_factorization A B hBA).Hom (exists_lattice_matrix_factorization A' B' h'),
      ∀ ι [Fintype ι] S, quotientEmbed (ψ.app ι S) = φ.app _ (quotientEmbed S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (exists_lattice_matrix_factorization A B hBA).Sub ι), ∃ T : (exists_lattice_matrix_factorization _ _ h').Sub ι, quotientEmbed T = φ.app _ (quotientEmbed S) :=
    fun ι _ S => ⟨_, quotientEmbed_quotientOf_of_between ((φ.app_replicate B).ge.trans (φ.mono (replicate_le_quotientEmbed S)))
      ((φ.mono (quotientEmbed_le_replicate S)).trans (φ.app_replicate A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => quotientEmbed_injective ?_⟩,
    fun S T => quotientEmbed_injective ?_⟩, quotientEmbed_injective ?_, quotientEmbed_injective ?_⟩,
    fun t S => quotientEmbed_injective ?_, fun t S => quotientEmbed_injective ?_⟩, lift⟩
  · simp only [lift, quotientEmbed_sup, app_sup]
  · simp only [lift, quotientEmbed_inf, app_inf]
  · simp only [lift, quotientEmbed_top, app_replicate]
  · simp only [lift, quotientEmbed_bot, app_replicate]
  · refine (lift _ _).trans ?_
    rw [quotientEmbed_map, quotientEmbed_map, app_sup, φ.mapComm, app_replicate]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [quotientEmbed_comap, quotientEmbed_comap, app_inf, φ.comapComm, app_replicate]
    exact congrArg (fun X => Sub.comap2 _ X ⊓ _) (lift _ S).symm
theorem GroupAction2.exists_quotient_lift {G : Type} [Group G] (a : GroupAction2 G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : GroupAction2 G (exists_lattice_matrix_factorization A B hBA),
      ∀ g ι [Fintype ι] S, quotientEmbed ((b.hom g).app ι S) = (a.hom g).app _ (quotientEmbed S) := by
  choose ψ hψ using fun g => (a.hom g).exists_quotient_lift hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => quotientEmbed_injective ?_, fun g h ι _ S => quotientEmbed_injective ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end SubmoduleSequence
theorem Hom.exists_pi_hom_map {I : Type} {N N' : I → SubmoduleModel.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (stack N).Hom (stack N'), ∀ ι [Fintype ι] S, Φ.app ι (piSub S) = piSub fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => exists_projection_hom (N := N) i
  exact ⟨Hom.piLift2 fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.piLift_app, Hom.comp_app2, hπ]⟩
end SubmoduleModel

end AuxiliaryTheory
