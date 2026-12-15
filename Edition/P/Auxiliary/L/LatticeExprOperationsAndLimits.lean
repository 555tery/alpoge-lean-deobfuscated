/- Reading edition
Constructs lattice expressions representing generator reindexing, constant stacking, and
tensor-like submodule products, proves eventual membership in closed submodule families,
and deduces a limit transfer statement from converging expression dimensions.
-/

module

public import P.Auxiliary.G.GradedSubmoduleIndependence

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem LatticeExpr.exists_reindex (f : A → B) (w : LatticeExpr R A ι) :
    ∃ w' : LatticeExpr R B ι, ∀ (M : SubmoduleModel.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.comap2 t) (hw M U)⟩

private theorem LatticeExpr.exists_stack2 (w : LatticeExpr R A ι) (κ : Type) [Fintype κ] : ∃ w' : LatticeExpr R A (ι × κ),
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.stack fun _ : κ => w.eval U := by
  have key : ∀ s : Finset κ, ∃ w' : LatticeExpr R A (ι × κ), ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).comap2 (selectionMatrix R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(LatticeExpr.bot Unit).comap 0, fun _ _ => comap_zero2 _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (selectionMatrix R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [pi_eq_finset_inf_comap] using key Finset.univ

private theorem LatticeExpr.exists_vectorTimesRow2 (w : LatticeExpr R A ι) (w' : LatticeExpr R A κ) : ∃ p : LatticeExpr R A (ι × κ),
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).vectorTimesRow (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := LatticeExpr.exists_stack2.{u} w κ
  obtain ⟨b, hb⟩ := LatticeExpr.exists_stack2.{u} w' ι
  refine ⟨a.inf (b.comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [vectorTimesRow, ← ha, ← hb]
  rfl

theorem LatticeExpr.eventually_eval_mem {I : Type*} {l : Filter I} {M : I → SubmoduleModel.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubmoduleModel.Closed2 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : LatticeExpr R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem FiniteRankModel.transfer_of_tendsto_dim_eval {I : Type*} {l : Filter I} [l.NeBot] {M : I →
    FiniteRankModel.{u} R} {N : FiniteRankModel.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : LatticeExpr R A ι), Tendsto (fun i => FiniteRankModel.size2 (M := M i) (w.eval (U i))) l
      (𝓝 (FiniteRankModel.size2 (M := N) (w.eval V))))
    {𝒱 otherFamily3 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubmoduleModel.Closed2 (𝒱 i)) (c' : ∀ i,
        SubmoduleModel.Closed2 (otherFamily3 i))
    (h : ∀ i, (M i).Indep (𝒱 i) (otherFamily3 i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ otherFamily3 i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : SubmoduleModel.Generated (Set.range fun a : Subtype p => V a) ι S) (hT : SubmoduleModel.Generated
        (Set.range fun a : Subtype p' => V a) κ T) :
    FiniteRankModel.size2 (M := N) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T := by
  obtain ⟨w, rfl⟩ := (SubmoduleModel.generated_iff_exists_expr _ _).1 hS
  obtain ⟨w', rfl⟩ := (SubmoduleModel.generated_iff_exists_expr _ _).1 hT
  obtain ⟨s, hs⟩ := LatticeExpr.exists_reindex.{u} Subtype.val w
  obtain ⟨t, ht⟩ := LatticeExpr.exists_reindex.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := LatticeExpr.exists_vectorTimesRow2.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [LatticeExpr.eventually_eval_mem c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w,
    LatticeExpr.eventually_eval_mem c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']

end AuxiliaryTheory
