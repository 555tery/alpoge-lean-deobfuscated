/- Reading edition
Shows lattice expressions are closed under finite infima, stacking and vector-row
products, and that generated subobjects are evaluations of uniform expressions that remain
generated in other models.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportG

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace LatticeExpr
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_finset_inf {J : Type} (s : Finset J) (w : J → LatticeExpr R A ι) :
    ∃ w' : LatticeExpr R A ι, ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨(LatticeExpr.bot ι).comap 0, fun M U => by simp [eval]⟩
  | cons j s _ ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨(w j).inf v, fun M U => by simp only [eval, e, Finset.inf_cons]⟩

theorem exists_stack (w : LatticeExpr R A ι) (κ : Type) [Fintype κ] : ∃ w' : LatticeExpr R A (ι × κ),
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), w'.eval U = SubmoduleModel.Sub.stack fun _ : κ => w.eval U := by
  obtain ⟨v, e⟩ := exists_finset_inf.{u} Finset.univ fun j : κ => w.comap (selectionMatrix R fun i => (i, j))
  exact ⟨v, fun M U => by rw [e, SubmoduleModel.Sub.pi_eq_finset_inf_comap]; rfl⟩

theorem exists_vectorTimesRow (w : LatticeExpr R A ι) (w' : LatticeExpr R A κ) : ∃ v : LatticeExpr R A (ι × κ),
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).vectorTimesRow (w'.eval U) := by
  obtain ⟨p, e⟩ := w.exists_stack.{u} κ
  obtain ⟨p', e'⟩ := w'.exists_stack.{u} ι
  classical
  exact ⟨p.inf (p'.comap fun (a : κ × ι) (b : ι × κ) => if a = b.swap then 1 else 0), fun M U => by
    rw [SubmoduleModel.Sub.vectorTimesRow, ← e, ← e']
    rfl⟩
end LatticeExpr

variable {N : Type} [SizedIndex N] {K : Type} [Field K] {Q : PartitionPath N → Prop}

theorem exists_expr_of_generated {M : FiniteRankModel.{u} K} {F : PartitionPath N → M.F} {A : Finset N} {ι :
    Type} [Fintype ι] {S : M.Sub ι}
    (hS : SubmoduleModel.Generated (supportedSteps Q F A) ι S) : ∃ w : LatticeExpr K ({x // Q x} × ℝ) ι, w.eval (stepAt Q F) = S ∧
      ∀ (M' : FiniteRankModel.{u} K) (F' : PartitionPath N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.Adapted2 A → (F' x).step a ∈ 𝒰) → SubmoduleModel.Generated 𝒰 ι (w.eval (stepAt Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, on, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx on)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.inf w', rfl, fun _ _ _ h => (e _ _ _ h).inf (e' _ _ _ h)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.sup w', rfl, fun _ _ _ h => (e _ _ _ h).sup (e' _ _ _ h)⟩
  | map t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.map t, rfl, fun _ _ _ h => (e _ _ _ h).map t⟩
  | comap t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.comap t, rfl, fun _ _ _ h => (e _ _ _ h).comap t⟩

end AuxiliaryTheory
