/- Reading edition
Defines matrix presentations of subobjects built from generators, kernels and projections,
computes their evaluation under joins, block sums and intersections, and relates volume
and dimension of kernel images.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
import P.Auxiliary.S.SubmoduleMembershipAndMatrixActions

@[expose] public section

open Matrix
noncomputable section
namespace AuxiliaryTheory.LinearPresentations
open SubmoduleModel SubmoduleModel.Sub
universe u

structure RankPresentation (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [fintypeNu : Fintype ν]
  [fintypeMu : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] RankPresentation.fintypeNu RankPresentation.fintypeMu

namespace RankPresentation
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : SubmoduleModel.{u} R}

def eval (d : RankPresentation R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.stack fun j => U (d.a j)).comap2 (selectionMatrix R Prod.snd) ⊓ comap2 d.k ⊥).map d.p

def IsRightInvertible (d : RankPresentation R A ι) : Prop := ∀ y z, ∃ x, act2 R d.k x = y ∧ act2 R d.p x = z

def gen (a : A) : RankPresentation R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def map_const_bot (ι : Type) : RankPresentation R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : RankPresentation R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : RankPresentation R A ι) : RankPresentation R A κ := ⟨d.a, d.k, t * d.p⟩
def sup2 (d d' : RankPresentation R A ι) : RankPresentation R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def blockSum (d : RankPresentation R A ι) (d' : RankPresentation R A κ) : RankPresentation R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def infComap (t : Matrix κ ι R) (d : RankPresentation R A ι) (d' : RankPresentation R A κ) : RankPresentation R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
variable (U : A → M.Sub Unit)

theorem mem_eval_iff {d : RankPresentation R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ act2 M.W d.k x = 0 ∧ act2 M.W d.p x = y := by
  simp only [eval, mem_map2, mem_inf2, mem_pi2, mem_comap2, arithmeticAction_selection_apply, mem_bot2, and_assoc]
  rfl

private theorem sum_elim_eq_zero_iff {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem eval_gen (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  simp only [mem_eval_iff, gen, arithmeticAction_zero_apply, arithmeticAction_one_apply]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx (), fun hy => ⟨y, fun _ => hy, trivial, rfl⟩⟩

theorem eval_bot2 : (map_const_bot ι).eval U = ⊥ := map_zero2 _

theorem eval_pow2 (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  simp only [mem_eval_iff, pow, arithmeticAction_zero_apply, arithmeticAction_one_apply, mem_step_iff_fixed]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx, fun hy => ⟨y, hy, trivial, rfl⟩⟩

theorem eval_map2 (t : Matrix κ ι R) (d : RankPresentation R A ι) : (d.map t).eval U = (d.eval U).map t :=
  (Sub.map_map2 ..).symm

theorem eval_sup (d d' : RankPresentation R A ι) : (d.sup2 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [mem_sup2, mem_eval_iff, sup2, arithmeticAction_fromBlocks, arithmeticAction_fromCols,
      arithmeticAction_zero_apply, zero_add, add_zero, sum_elim_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩

theorem eval_blockSum (d : RankPresentation R A ι) (d' : RankPresentation R A κ) : (d.blockSum d').eval U =
    (d.eval U).blockSum (d'.eval U) :=
  Sub.ext fun y => by
    simp only [mem_prod2, mem_eval_iff, blockSum, arithmeticAction_fromBlocks, arithmeticAction_zero_apply,
        zero_add, add_zero, sum_elim_eq_zero_iff]
    constructor
    · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
      exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', rfl⟩
    · rintro ⟨⟨x, hx, hk, e⟩, x', hx', hk', e'⟩
      exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun e'⟩)⟩

theorem eval_interComap (t : Matrix κ ι R) (d : RankPresentation R A ι) (d' : RankPresentation R A κ) :
    (d.infComap t d').eval U = d.eval U ⊓ (d'.eval U).comap2 t := Sub.ext fun y => by
  simp only [mem_inf2, mem_comap2, mem_eval_iff, infComap, arithmeticAction_fromRows, arithmeticAction_fromBlocks,
      arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_neg_apply,
    arithmeticAction_mul_apply, zero_add, add_zero, sum_elim_eq_zero_iff, add_neg_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section IsRightInvertible
theorem gen_rightInvertible (a : A) : (gen a : RankPresentation R A Unit).IsRightInvertible := fun _ z =>
    ⟨z, funext Empty.rec, arithmeticAction_one_apply z⟩

omit [Fintype κ] in
theorem IsRightInvertible.map {t : Matrix κ ι R} (ht : Function.Surjective (act2 R t)) {d : RankPresentation R A ι}
    (h : d.IsRightInvertible) :
    (d.map t).IsRightInvertible := fun y z => by
  obtain ⟨z, rfl⟩ := ht z
  obtain ⟨x, hk, rfl⟩ := h y z
  exact ⟨x, hk, arithmeticAction_mul_apply ..⟩

omit [Fintype ι] [Fintype κ] in
theorem IsRightInvertible.blockSum {d : RankPresentation R A ι} {d' : RankPresentation R A κ} (h :
    d.IsRightInvertible) (h' : d'.IsRightInvertible) : (d.blockSum d').IsRightInvertible := by
  change ∀ y z, ∃ x, act2 R (fromBlocks d.k 0 0 d'.k) x = y ∧ act2 R (fromBlocks d.p 0 0 d'.p) x = z
  simp only [arithmeticAction_fromBlocks, arithmeticAction_zero_apply, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h (y ∘ .inl) (z ∘ .inl)
  obtain ⟨x', hk', hp'⟩ := h' (y ∘ .inr) (z ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', Sum.elim_comp_inl_inr, and_self]

theorem IsRightInvertible.infComap (t : Matrix κ ι R) {d : RankPresentation R A ι} {d' : RankPresentation R A κ}
    (h : d.IsRightInvertible) (h' : d'.IsRightInvertible) :
    (d.infComap t d').IsRightInvertible := by
  change ∀ y z, ∃ x, act2 R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p))) x = y ∧
    act2 R (fromCols d.p (0 : Matrix ι d'.ν R)) x = z
  simp only [arithmeticAction_fromRows, arithmeticAction_fromBlocks, arithmeticAction_fromCols,
      arithmeticAction_zero_apply, arithmeticAction_neg_apply, arithmeticAction_mul_apply, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ .inl) z
  obtain ⟨x', hk', hp'⟩ := h' ((y ∘ .inl) ∘ .inr) (act2 R t z - y ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', neg_sub, add_sub_cancel, Sum.elim_comp_inl_inr, and_self]
end IsRightInvertible

theorem exists_normal_form (d : RankPresentation R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.IsRightInvertible → Function.Surjective (act2 R (fromRows k p))) ∧ ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.stack (fun j => U (a j)) ⊓ comap2 k ⊥).map p := by
  let a := (Fintype.equivFin d.ν).symm
  let b := (Fintype.equivFin d.μ).symm
  let e : Unit × Fin (Fintype.card d.ν) ≃ d.ν := (Equiv.uniqueProd _ _).trans a
  have back : ∀ {W : Type _} (x : d.ν → W), (x ∘ e) ∘ e.symm = x := fun x =>
    funext fun j => congrArg x (e.apply_symm_apply j)
  refine ⟨_, _, d.a ∘ a, d.k.submatrix b e, d.p.submatrix id e, fun h y => ?_, fun M U => Sub.ext fun y => ?_⟩
  · obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ b.symm) (y ∘ .inr)
    refine ⟨x ∘ e, ?_⟩
    simp only [arithmeticAction_fromRows, arithmeticAction_submatrix, Function.comp_assoc, e.self_comp_symm, b.symm_comp_self, hk, hp,
      Function.comp_id, Sum.elim_comp_inl_inr]
  · have kernel : ∀ z : d.μ → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
      ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
    simp only [mem_eval_iff, mem_map2, mem_inf2, mem_pi2, mem_comap2, arithmeticAction_submatrix, mem_bot2, kernel, Function.comp_id]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end RankPresentation

theorem volume_ker_map_eq_sub {R : Type} [CommRing R] (N : MeasuredLattice.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toSubmoduleModel.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.volume3 ((S ⊓ comap2 k ⊥).map p) = N.volume3 (S.map (fromRows k p)) - N.volume3 (S.map k) := by
  classical
  have split := MeasuredLattice.volume_eq_add_of_split (μ := ι) (κ := κ) (fromRows 0 1) (fromCols 1 0) (fromCols 0 1) (fromRows 1 0)
    (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols]; simp [fromBlocks_add])
    (by simp [fromCols_mul_fromRows]) h
  have sub : (S.map (fromRows k p)).comap2 (fromRows 0 1) = (S ⊓ comap2 k ⊥).map p := Sub.ext fun y => by
    simp only [mem_comap2, mem_map2, mem_inf2, mem_bot2, arithmeticAction_fromRows, arithmeticAction_zero_apply,
        arithmeticAction_one_apply, Sum.elim_eq_iff, and_assoc]
  rw [split, sub, Sub.map_map2, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, add_sub_cancel_right]

theorem dim_map_inf_ker_eq_dim_sub {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    FiniteRankModel.size2 ((S ⊓ comap2 k ⊥).map p : M.Sub ι) =
      FiniteRankModel.size2 (S.map (fromRows k p) : M.Sub _) - FiniteRankModel.size2 (S.map k : M.Sub κ) := by
  have kernel : comap2 (fromRows k p) (⊥ : M.Sub _) = comap2 k ⊥ ⊓ comap2 p ⊥ := Sub.ext fun x => by
    simp [arithmeticAction_fromRows, funext_iff]
  have h₁ := FiniteRankModel.dim_eq_map_add_ker k S
  have h₂ := FiniteRankModel.dim_eq_map_add_ker (fromRows k p) S
  have h₃ := FiniteRankModel.dim_eq_map_add_ker p (S ⊓ comap2 k ⊥)
  rw [kernel, ← inf_assoc] at h₂
  linarith

end AuxiliaryTheory.LinearPresentations
