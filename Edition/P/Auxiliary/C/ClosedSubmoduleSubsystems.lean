/- Reading edition
Constructs subsystems from families closed under lattice and matrix operations, proves
generation and lifting properties, and establishes completeness under metric closure.
-/

module

public import P.Auxiliary.D.DimensionTheoryOnSubobjectLattices

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M N : SubmoduleModel.{u} R} {ι : Type} [hι : Fintype ι]

structure IsClosedFamily (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.comap2 t ∈ C ι

theorem generated_isClosedFamily (𝒰 : Set (M.Sub Unit)) : IsClosedFamily fun ι _ => {A | Generated 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩

namespace IsClosedFamily
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem mem_subsystem_iff (A : M.Sub ι) : (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩

variable (h : IsClosedFamily C)
include h

theorem isSubmoduleSystem : IsSubmoduleSystem R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (mem_subsystem_iff ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (mem_subsystem_iff (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (mem_subsystem_iff (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (mem_subsystem_iff (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  closedUnderReindexing := fun t A ⟨a, ha⟩ => (mem_subsystem_iff (Sub.comap2 t ⟨A, a⟩)).2 (h.comap t ha)

def rankStructure : SubmoduleModel.{u} R :=
  SubmoduleModel.of_dist_le2 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.isSubmoduleSystem

def genericFiberProjection : h.rankStructure.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  mapComm _ _ := rfl
  comapComm _ _ := rfl

theorem range_projection_eq : Set.range (h.genericFiberProjection.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (mem_subsystem_iff A).2 hA⟩, rfl⟩⟩

theorem mem_of_generated {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : Generated 𝒰 ι A) : A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.rankStructure where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (mem_subsystem_iff _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_bot (ι := ι)) :) }
  mapComm t A := Subtype.ext (congrArg Subtype.val (φ.mapComm t A) :)
  comapComm t A := Subtype.ext (congrArg Subtype.val (φ.comapComm t A) :)
end IsClosedFamily

theorem Hom.generated_image_isClosedFamily (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    IsClosedFamily fun ι _ => {B | ∃ A, Generated 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, .bot ι, φ.app_bot⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.app_inf A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.app_sup A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.mapComm t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.comapComm t A⟩

theorem Hom.exists_generated_preimage (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : Generated 𝒰 ι B) :
    ∃ A, Generated 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.generated_image_isClosedFamily 𝒱).mem_of_generated (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end SubmoduleModel

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem closure_isClosedFamily (h : SubmoduleModel.IsClosedFamily C) : SubmoduleModel.IsClosedFamily fun ι _ =>
    ValuedLattice.valClosure (L := M.Sub ι) (C ι) where
  bot ι _ := ValuedLattice.subset_valClosure _ (h.bot ι)
  inf a b := ValuedLattice.infClosed_valClosure (fun _ a _ b => h.inf a b) a b
  sup a b := ValuedLattice.supClosed_valClosure (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (dist_map_le2 t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.comap2 t, h.comap t hB, (dist_comap_le t A B).trans_lt d⟩

theorem subsystem_isMeasuredSystem (h : SubmoduleModel.IsClosedFamily C) :
    IsMeasuredSystem h.rankStructure fun A B => M.rel (h.genericFiberProjection.app _ A) (h.genericFiberProjection.app _ B) where
  rel_eq_zero_of_le l := M.rel_eq_zero_of_le (h.genericFiberProjection.mono l)
  rel_refl A B := by rw [h.genericFiberProjection.app_inf, M.rel_refl]
  rel_add l l' := M.rel_add (h.genericFiberProjection.mono l) (h.genericFiberProjection.mono l')
  rel_map t A B := by rw [h.genericFiberProjection.app_sup, h.genericFiberProjection.mapComm,
      h.genericFiberProjection.comapComm, M.rel_map]

theorem mem_closure_of_rel_tendsto_zero {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ ValuedLattice.valClosure s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [rel_eq_ofReal, rel_eq_ofReal, ← ENNReal.ofReal_add (ValuedLattice.rel_nonneg ..) (ValuedLattice.rel_nonneg ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [ValuedLattice.valDist_comm, ValuedLattice.valDist_eq_rel_add_rel]

theorem subsystem_isStrictCompleteFinite (h : SubmoduleModel.IsClosedFamily C) (hc : ∀ ι [Fintype ι],
    ValuedLattice.valClosure (L := M.Sub ι) (C ι) ⊆ C ι) : IsStrictCompleteFinite
    (MeasuredSystem.of_dist_le2 h.rankStructure (fun A B => M.rel (h.genericFiberProjection.app _ A)
        (h.genericFiberProjection.app _ B)) (subsystem_isMeasuredSystem h)) where
  strict e := M.strict e
  complete := MeasuredSystem.complete_of_cauchy_converges fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.exists_limit_of_cauchy (fun n => h.genericFiberProjection.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.range_projection_eq.ge (hc ι (mem_closure_of_rel_tendsto_zero (fun n =>
        h.range_projection_eq.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end FiniteRankModel

end AuxiliaryTheory
