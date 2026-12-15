/- Reading edition
Defines systems of submodules equipped with an extended relative size satisfying
additivity and matrix compatibility, plus strictness, completeness, and finiteness, with
constructors from bundled properties.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure MeasuredSystem (R : Type) [CommRing R] extends SubmoduleModel.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toSubmoduleModel.Sub ι → toSubmoduleModel.Sub ι → ℝ≥0∞
  rel_eq_zero_of_le : ∀ {ι} [Fintype ι] {A B : toSubmoduleModel.Sub ι}, A ≤ B → rel A B = 0
  rel_refl : ∀ {ι} [Fintype ι] (A B : toSubmoduleModel.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toSubmoduleModel.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toSubmoduleModel.Sub ι) (B : toSubmoduleModel.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comap2 t)

structure MeasuredSystem.Complete2 {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.toSubmoduleModel.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toSubmoduleModel.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

structure StrictMeasuredSystem (R : Type) [CommRing R] extends MeasuredSystem.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toSubmoduleModel.Sub ι}, rel A B = 0 → A ≤ B
  complete : toMeasuredSystem.Complete2

structure FiniteRankModel (R : Type) [CommRing R] extends StrictMeasuredSystem.{u} R where
  fin : rel (⊤ : toSubmoduleModel.Sub Unit) ⊥ ≠ ∞

structure IsMeasuredSystem {R : Type} [CommRing R] (M : SubmoduleModel.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  rel_eq_zero_of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  rel_refl : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comap2 t)
@[reducible] def MeasuredSystem.of_dist_le2 {R : Type} [CommRing R] (M : SubmoduleModel.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : IsMeasuredSystem M rel) :
    MeasuredSystem.{u} R where
  toSubmoduleModel := M
  rel := rel
  rel_eq_zero_of_le := h.rel_eq_zero_of_le
  rel_refl := h.rel_refl
  rel_add := h.rel_add
  rel_map := h.rel_map
structure IsStrictCompleteFinite {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.toSubmoduleModel.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.Complete2
  fin : M.rel (⊤ : M.toSubmoduleModel.Sub Unit) ⊥ ≠ ∞
@[reducible] def FiniteRankModel.of_dist_le2 {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) (h : IsStrictCompleteFinite M) :
    FiniteRankModel.{u} R where
  toMeasuredSystem := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

end AuxiliaryTheory
