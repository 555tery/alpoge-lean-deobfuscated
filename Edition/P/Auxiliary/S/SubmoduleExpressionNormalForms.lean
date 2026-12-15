/- Reading edition
Defines lattice expressions and right-invertible block expressions over generating
subobjects, reduces each to a normal form built from stacks, kernels and maps, and derives
volume formulas and membership in closed families.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
import P.Auxiliary.M.MeasuredSubmoduleLatticeValuation
import P.Auxiliary.S.SubmoduleMembershipAndMatrixActions
import P.Auxiliary.M.MatrixPresentationsOfSubobjects

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

abbrev intMatrixCast (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def IsRightInvertible {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem isRightInvertible_iff_mul_eq_one {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ R} :
    IsRightInvertible v ↔ ∃ s : Matrix κ ρ R, v * s = 1 :=
  exists_congr fun s => by simp only [← Matrix.ext_iff, Matrix.one_apply]; congr!

private theorem isRightInvertible_iff_surjective {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : IsRightInvertible v ↔ Function.Surjective (act2 R v) := by
  classical
  exact isRightInvertible_iff_mul_eq_one.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem IsRightInvertible.remove_unit_factor {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : IsRightInvertible t) : IsRightInvertible (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun r r' => by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'⟩

private theorem IsRightInvertible.of_from_rows {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : IsRightInvertible (Matrix.fromRows k p)) : IsRightInvertible k :=
  isRightInvertible_iff_surjective.2 fun y =>
    let ⟨x, hx⟩ := isRightInvertible_iff_surjective.1 h (Sum.elim y 0)
    ⟨x, (Sum.elim_eq_iff.1 ((arithmeticAction_fromRows k p x).symm.trans hx)).1⟩

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R}

def Sub.span_bounded_elements_eq_top {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.mapVector (fun j => v j i) (U i)

theorem Sub.combine_eq_stack_map {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.span_bounded_elements_eq_top v U = (Sub.stack U).map fun j (p : Unit × κ) => v j p.2 :=
  Subtype.ext (((Sub.val_finset_sup ..).trans (Finset.sup_univ_eq_iSup _)).trans (MeasuredSystem2.iSup_scaled_eq_map v U))
theorem Sub.map_combine {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.span_bounded_elements_eq_top v U).map p = Sub.span_bounded_elements_eq_top (p * v) U := by
  rw [Sub.combine_eq_stack_map, Sub.combine_eq_stack_map]
  exact Sub.map_map2 ..
private theorem Sub.stack_map_eq_combine {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.stack U).map t = Sub.span_bounded_elements_eq_top (Matrix.of fun r j => t r ((), j)) U :=
  (Sub.combine_eq_stack_map (Matrix.of fun r j => t r ((), j)) U).symm
end SubmoduleModel

theorem FiniteRankModel.combine_eq_iSup {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (SubmoduleModel.Sub.span_bounded_elements_eq_top v U : M.Sub ρ) = ⨆ i, SubmoduleModel.Sub.mapVector (fun j => v j i) (U i) :=
  Finset.sup_univ_eq_iSup (β := M.Sub ρ) _

inductive LatticeExpr (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : LatticeExpr R A Unit
  | bot (ι : Type) [Fintype ι] : LatticeExpr R A ι
  | inf {ι : Type} [Fintype ι] (w w' : LatticeExpr R A ι) : LatticeExpr R A ι
  | sup {ι : Type} [Fintype ι] (w w' : LatticeExpr R A ι) : LatticeExpr R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : LatticeExpr R A ι) : LatticeExpr R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : LatticeExpr R A κ) : LatticeExpr R A ι

inductive BlockExpr (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : BlockExpr R A Unit
  | blockSum {ι κ : Type} [Fintype ι] [Fintype κ] (e : BlockExpr R A ι) (e' : BlockExpr R A κ) : BlockExpr R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : IsRightInvertible t) (e : BlockExpr R A ι) : BlockExpr R A κ
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : BlockExpr R A ι) (e' : BlockExpr R A κ) :
      BlockExpr R A ι

variable {R : Type} [CommRing R] {A : Type}

def LatticeExpr.eval {M : SubmoduleModel.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], LatticeExpr R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @LatticeExpr.bot _ _ _ _ _ => ⊥
  | _, _, @LatticeExpr.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @LatticeExpr.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @LatticeExpr.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @LatticeExpr.comap _ _ _ _ _ _ _ t w => (w.eval U).comap2 t

def BlockExpr.eval {M : SubmoduleModel.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], BlockExpr R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @BlockExpr.blockSum _ _ _ _ _ _ _ e e' => (e.eval U).blockSum (e'.eval U)
  | _, _, @BlockExpr.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @BlockExpr.infComap _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).comap2 t

theorem SubmoduleModel.generated_iff_exists_expr {M : SubmoduleModel.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    SubmoduleModel.Generated (Set.range U) ι S ↔ ∃ w : LatticeExpr R A ι, w.eval U = S := by
  constructor
  · intro h
    induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.inf w', rfl⟩
    | sup _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.sup w', rfl⟩
    | map t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.map t, rfl⟩
    | comap t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.comap t, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ a b => exact a.inf b
    | sup _ _ a b => exact a.sup b
    | map t _ a => exact a.map t
    | comap t _ a => exact a.comap t

private theorem LatticeExpr.exists_diagram_eval_eq {ι : Type} [Fintype ι] (w : LatticeExpr R A ι) : ∃ d : LinearPresentations.RankPresentation R (Option A) ι,
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by rw [LinearPresentations.RankPresentation.eval_gen]; rfl⟩
  | bot ι => exact ⟨.map_const_bot ι, fun M U => by rw [LinearPresentations.RankPresentation.eval_bot2]; rfl⟩
  | inf _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.infComap 1 d', fun M U => by rw [LinearPresentations.RankPresentation.eval_interComap, SubmoduleModel.Sub.comap_one, LatticeExpr.eval, hd, hd']⟩
  | sup _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.sup2 d', fun M U => by rw [LinearPresentations.RankPresentation.eval_sup, LatticeExpr.eval, hd, hd']⟩
  | map t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨d.map t, fun M U => by rw [LinearPresentations.RankPresentation.eval_map2, LatticeExpr.eval, hd]⟩
  | comap t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨(LinearPresentations.RankPresentation.pow none _).infComap t d, fun M U => by
      rw [LinearPresentations.RankPresentation.eval_interComap, LinearPresentations.RankPresentation.eval_pow2, Option.elim_none, SubmoduleModel.Sub.pow_top, top_inf_eq, LatticeExpr.eval, hd]⟩

private theorem BlockExpr.exists_presentation_of_block_expr {ι : Type} [Fintype ι] (e : BlockExpr R A ι) : ∃ d : LinearPresentations.RankPresentation R A ι, d.IsRightInvertible ∧
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, LinearPresentations.RankPresentation.gen_rightInvertible a, fun M U => by rw [LinearPresentations.RankPresentation.eval_gen]; rfl⟩
  | blockSum _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.blockSum d', h.blockSum h', fun M U => by rw [LinearPresentations.RankPresentation.eval_blockSum, BlockExpr.eval, hd, hd']⟩
  | map t ht _ a =>
    obtain ⟨d, h, hd⟩ := a
    exact ⟨d.map t, h.map (isRightInvertible_iff_surjective.1 ht), fun M U => by rw [LinearPresentations.RankPresentation.eval_map2, BlockExpr.eval, hd]⟩
  | infComap t _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.infComap t d', h.infComap t h', fun M U => by rw [LinearPresentations.RankPresentation.eval_interComap, BlockExpr.eval, hd, hd']⟩

theorem LatticeExpr.exists_gaussian_dim {ι : Type} [Fintype ι] (w : LatticeExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit),
        w.eval U = (SubmoduleModel.Sub.stack (fun j => (a j).elim ⊤ U) ⊓ SubmoduleModel.Sub.comap2 k ⊥).map p :=
  let ⟨d, hd⟩ := w.exists_diagram_eval_eq
  let ⟨n, m, a, k, p, _, h⟩ := d.exists_normal_form
  ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem BlockExpr.exists_gaussian_dim {ι : Type} [Fintype ι] (e : BlockExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      IsRightInvertible (Matrix.fromRows k p) ∧ ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit),
        e.eval U = (SubmoduleModel.Sub.stack (fun j => U (a j)) ⊓ SubmoduleModel.Sub.comap2 k ⊥).map p :=
  let ⟨d, jet_block_map_eq_top, hd⟩ := e.exists_presentation_of_block_expr
  let ⟨n, m, a, k, p, surj, h⟩ := d.exists_normal_form
  ⟨n, m, a, k, p, isRightInvertible_iff_surjective.2 (surj jet_block_map_eq_top), fun M U => (hd M U).trans (h M U)⟩

theorem LatticeExpr.exists_dim_formula {ι : Type} [Fintype ι] (w : LatticeExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : FiniteRankModel.{u} R) (U : A → M.Sub Unit), FiniteRankModel.size2 (M := M) (w.eval U) =
        FiniteRankModel.size2 (M := M) (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun j => (a j).elim ⊤ U) -
          FiniteRankModel.size2 (M := M) (SubmoduleModel.Sub.span_bounded_elements_eq_top v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w.exists_gaussian_dim
  refine ⟨n, m, a, .of fun r j => Matrix.fromRows k p r ((), j), .of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h, LinearPresentations.dim_map_inf_ker_eq_dim_sub, SubmoduleModel.Sub.stack_map_eq_combine, SubmoduleModel.Sub.stack_map_eq_combine]
theorem LatticeExpr.tendsto_eval_dim {I : Type*} (l : Filter I) (M : I → FiniteRankModel.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : FiniteRankModel.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => FiniteRankModel.size2 (M := M i) (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (FiniteRankModel.size2 (M := N) (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : LatticeExpr R A ι) :
    Tendsto (fun i => FiniteRankModel.size2 (M := M i) (w.eval (U i))) l (𝓝 (FiniteRankModel.size2 (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := LatticeExpr.exists_dim_formula.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)
theorem LatticeExpr.exists_list_dist_bound {ι : Type} [Fintype ι] (w : LatticeExpr R A ι) : ∃ (l : List A), ∀ (M : FiniteRankModel.{u} R)
    (U V : A → M.Sub Unit), ValuedLattice.dist2 (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => ValuedLattice.dist2 (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [LatticeExpr.eval]⟩
  | bot ι => exact ⟨[], fun M U V => (ValuedLattice.valDist_self _).le⟩
  | inf w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (ValuedLattice.valDist_triangle _ (w.eval V ⊓ w'.eval U) _).trans (add_le_add ((ValuedLattice.valDist_inf_le ..).trans (h ..)) ?_)
    rw [LatticeExpr.eval, inf_comm, inf_comm (w.eval V)]
    exact (ValuedLattice.valDist_inf_le ..).trans (h' ..)
  | sup w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (ValuedLattice.valDist_triangle _ (w.eval V ⊔ w'.eval U) _).trans (add_le_add ((ValuedLattice.valDist_sup_le ..).trans (h ..)) ?_)
    rw [LatticeExpr.eval, sup_comm, sup_comm (w.eval V)]
    exact (ValuedLattice.valDist_sup_le ..).trans (h' ..)
  | map t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (FiniteRankModel.dist_map_le2 ..).trans (h ..)⟩
  | comap t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (FiniteRankModel.dist_comap_le ..).trans (h ..)⟩
theorem exists_int_matrix_combine {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : SubmoduleModel.{u} ℚ) (U : κ → M.Sub Unit), SubmoduleModel.Sub.span_bounded_elements_eq_top v U = SubmoduleModel.Sub.span_bounded_elements_eq_top (intMatrixCast ℚ v') U := by
  refine ⟨v.num, fun M U => ?_⟩
  have unit : IsUnit (v.den : ℚ)⁻¹ := (inv_ne_zero (Nat.cast_ne_zero.2 v.den_ne_zero)).isUnit
  rw [SubmoduleModel.Sub.combine_eq_stack_map, SubmoduleModel.Sub.combine_eq_stack_map, ← SubmoduleModel.Sub.map_smul_of_isUnit unit (fun j p => intMatrixCast ℚ v.num j _)]
  congr 1
  funext j p
  exact (congrFun₂ v.inv_denom_smul_num j p.2).symm

namespace MeasuredLattice
variable (N : MeasuredLattice.{u} R)
private theorem map_mem_of_rightInvertible {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : IsRightInvertible t)
    {S : N.toSubmoduleModel.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := isRightInvertible_iff_mul_eq_one.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem eval_mem2 {U : A → N.toSubmoduleModel.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : BlockExpr R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | blockSum _ _ a b => exact N.isClosed2 _ a _ b
  | map t ht _ a => exact N.map_mem_of_rightInvertible ht a
  | infComap t _ _ a b => exact N.inf_comap_int_mem t _ a _ b
theorem combine_mem {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (hWitness : IsRightInvertible v)
    {U : κ → N.toSubmoduleModel.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : SubmoduleModel.Sub.span_bounded_elements_eq_top v U ∈ N.L ρ := by
  obtain ⟨s, hs⟩ := hWitness
  rw [SubmoduleModel.Sub.combine_eq_stack_map]
  refine N.map_mem_of_rightInvertible (t := .of fun r p => v r p.2) ⟨.of fun p r => s p.2 r, fun r r' => ?_⟩ (iInf_comap_mem hU)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'
def GeneratesByApproximation (U : A → N.toSubmoduleModel.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : BlockExpr R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end MeasuredLattice

theorem BlockExpr.volume_eval_eq_sub {ι : Type} [Fintype ι] (e : BlockExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      IsRightInvertible v ∧ IsRightInvertible v' ∧ ∀ (N : MeasuredLattice.{u} R) (U : A → N.toSubmoduleModel.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.volume3 (e.eval U) = N.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun j => U (a j)) - N.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, jet_block_map_eq_top, h⟩ := e.exists_gaussian_dim
  refine ⟨n, m, a, _, _, jet_block_map_eq_top.remove_unit_factor, jet_block_map_eq_top.of_from_rows.remove_unit_factor, fun N U hU => ?_⟩
  rw [h, LinearPresentations.volume_ker_map_eq_sub N _ k p (N.map_mem_of_rightInvertible jet_block_map_eq_top (MeasuredLattice.iInf_comap_mem fun j => hU (a j))),
    SubmoduleModel.Sub.stack_map_eq_combine, SubmoduleModel.Sub.stack_map_eq_combine]
theorem BlockExpr.volume_eval_scale (N N' : MeasuredLattice.{u} R) (U : A → N.toSubmoduleModel.Sub Unit) (U' : A → N'.toSubmoduleModel.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), IsRightInvertible v →
      N'.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun j => U' (a j)) = c * N.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : BlockExpr R A ι) : N'.volume3 (e.eval U') = c * N.volume3 (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have volume3 : ∀ e : BlockExpr R A ι, N'.volume3 (e.eval U') = c * N.volume3 (e.eval U) := fun e => by
    obtain ⟨n, m, a, v, v', hWitness, hv', value⟩ := e.volume_eval_eq_sub
    rw [value N U hU, value N' U' hU', h v a hWitness, h v' a hv', mul_sub]
  have rel : ∀ (P : MeasuredLattice.{u} R) (V : A → P.toSubmoduleModel.Sub Unit), (∀ a, V a ∈ P.L Unit) → P.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (P.volume3 (e.eval V) - P.volume3 ((e.infComap 1 e').eval V)) := fun P V hV => by
    rw [BlockExpr.eval, SubmoduleModel.Sub.comap_one]
    exact MeasuredLattice.rel_eq_ofReal ⟨_, P.eval_mem2 hV e⟩ ⟨_, P.eval_mem2 hV e'⟩
  refine ⟨volume3 e, ?_⟩
  rw [rel N U hU, rel N' U' hU', volume3, volume3, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end AuxiliaryTheory
