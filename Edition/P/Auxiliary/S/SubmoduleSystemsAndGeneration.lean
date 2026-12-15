/- Reading edition
Defines collections of submodules of coordinate powers closed under lattice operations and
matrix images or preimages, their morphisms, group actions, and the inductively generated
subsystem.
-/

module

public import P.Auxiliary.M.MatrixActionOnModuleTuples

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure SubmoduleModel (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [instAddCommGroup3 : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (act2 W t) ∈ D κ
  closedUnderReindexing : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (act2 W t) ∈ D ι
attribute [instance] SubmoduleModel.instAddCommGroup3 SubmoduleModel.mod

namespace SubmoduleModel
variable {R : Type} [CommRing R] (M : SubmoduleModel.{u} R)
theorem top_mem2 (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.closedUnderReindexing (0 : Matrix ι ι R) (M.bot_mem ι)
  rwa [arithmeticAction_zero, Submodule.comap_zero] at h
theorem blockSum_mem {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    blockSum A B ∈ M.D (ι ⊕ κ) := by
  have h₁ := M.closedUnderReindexing (selectionMatrix R (Sum.inl : ι → ι ⊕ κ)) hA
  have h₂ := M.closedUnderReindexing (selectionMatrix R (Sum.inr : κ → ι ⊕ κ)) hB
  rw [arithmeticAction_selection] at h₁ h₂
  exact M.inf_mem h₁ h₂
theorem iInf_mem {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)}
    (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.top_mem2 ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.top_mem2 ι⟩
  le_top _ := le_top (α := Submodule R (ι → M.W))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := bot_le (α := Submodule R (ι → M.W))
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (act2 M.W t), M.map_mem t A.2⟩
def Sub.comap2 (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (act2 M.W t), M.closedUnderReindexing t B.2⟩
def Sub.blockSum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  ⟨AuxiliaryTheory.blockSum A.1 B.1, M.blockSum_mem A.2 B.2⟩
theorem iInf_comap_mem {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.iInf_mem fun j => by
    have h := M.closedUnderReindexing (selectionMatrix R fun i : ι => (i, j)) (A j).2
    rwa [arithmeticAction_selection] at h
def Sub.stack {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), iInf_comap_mem A⟩
theorem pow_mem_scaled_span (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.iInf_mem fun i => by
    have h := M.closedUnderReindexing (selectionMatrix R fun _ : Unit => i) U.2
    rw [arithmeticAction_selection] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), pow_mem_scaled_span ι U⟩
def Sub.mapVector (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : SubmoduleModel.{u} R) (N : SubmoduleModel.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  mapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  comapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.comap2 t) = (app κ B).comap2 t
structure CompatibleOrder (M : SubmoduleModel.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι},
    le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.comap2 t) (B.comap2 t)
end SubmoduleModel
namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R}
inductive Generated (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → Generated 𝒰 Unit U
  | bot (ι) [Fintype ι] : Generated 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : Generated 𝒰 ι A → Generated 𝒰 ι B → Generated 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : Generated 𝒰 ι A → Generated 𝒰 ι B → Generated 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : Generated 𝒰 ι A → Generated 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : Generated 𝒰 κ B → Generated 𝒰 ι (B.comap2 t)
end SubmoduleModel
structure SubmoduleModel.GroupAction2 {R : Type} [CommRing R] (G : Type) [Group G] (M : SubmoduleModel.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure IsSubmoduleSystem (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (act2 W t) ∈ D κ
  closedUnderReindexing : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (act2 W t) ∈ D ι
@[reducible] def SubmoduleModel.of_dist_le2 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : IsSubmoduleSystem R W D) : SubmoduleModel.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  closedUnderReindexing := h.closedUnderReindexing

end AuxiliaryTheory
