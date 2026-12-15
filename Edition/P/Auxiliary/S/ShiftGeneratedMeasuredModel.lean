/- Reading edition
Constructs order isomorphisms on generated sublattices from real shifts of generators and
uses them to build a measured model with explicit levels.
-/

module

public import P.Auxiliary.C.ClosedEvaluationCorrespondence
public import P.Auxiliary.S.ShiftDataAndRealizations

@[expose] public section

open Filter Topology
open scoped ENNReal AuxiliaryTheory.SubmoduleMetric
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub BlockExpr

structure ShiftGeneratorData {R : Type} [CommRing R] (M : StrictMeasuredSystem.{u} R) (A : Type) where
  U : A → M.toSubmoduleModel.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, PreservesEvalRelations U (U ∘ σ s)
  shift_add3 : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  shift_zero5 : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  rel_shift_origin : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace ShiftGeneratorData
variable {R : Type} [CommRing R] {M : StrictMeasuredSystem.{u} R} {A : Type} (X : ShiftGeneratorData M A) {ι κ : Type} [Fintype ι] [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.toSubmoduleModel.Sub ι) where
  carrier := valClosure X.U ι
  supClosed' _ h _ h' := sup_mem_graphClosure h h'
  infClosed' _ h _ h' := inf_mem_graphClosure h h'

def shiftAux (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).exists_snd_of_mem_generated S.2).choose, snd_mem_generated_of_comp ((X.isom s).exists_snd_of_mem_generated S.2).choose_spec⟩

theorem shiftAux_mem_relation (s : ℝ) (S : X.L ι) : (S.1, (X.shiftAux s S).1) ∈ evalGraphClosure X.U (X.U ∘ X.σ s) ι :=
  ((X.isom s).exists_snd_of_mem_generated S.2).choose_spec

theorem shiftAux_eq_of_mem_relation {s : ℝ} {S : X.L ι} {S' : M.toSubmoduleModel.Sub ι} (h : (S.1, S') ∈ evalGraphClosure X.U (X.U ∘ X.σ s) ι) :
    (X.shiftAux s S).1 = S' := (X.isom s).unique2 (X.shiftAux_mem_relation s S) h

theorem shiftAux_add (s t : ℝ) (S : X.L ι) : X.shiftAux (s + t) S = X.shiftAux s (X.shiftAux t S) := by
  refine Subtype.ext (X.shiftAux_eq_of_mem_relation ?_)
  rw [show X.U ∘ X.σ (s + t) = (X.U ∘ X.σ s) ∘ X.σ t from funext (X.shift_add3 s t)]
  exact (X.isom s).graphClosure_comp_reindex (X.shiftAux_mem_relation t S) (X.shiftAux_mem_relation s _)

theorem shiftAux_zero (S : X.L ι) : X.shiftAux 0 S = S := by
  refine Subtype.ext (X.shiftAux_eq_of_mem_relation ?_)
  rw [show X.U ∘ X.σ 0 = X.U from funext X.shift_zero5]
  exact S.2

def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.shiftAux s
  invFun := X.shiftAux (-s)
  left_inv S := by rw [← shiftAux_add, neg_add_cancel, shiftAux_zero]
  right_inv S := by rw [← shiftAux_add, add_neg_cancel, shiftAux_zero]
  map_rel_iff' := (X.isom s).app_le_app_iff (X.shiftAux_mem_relation s _) (X.shiftAux_mem_relation s _)

theorem shiftAux_generator_pow (s : ℝ) (a : A) :
    (X.shiftAux s ⟨(X.U a).pow ι, pow_pair_mem_graphClosure a⟩).1 = (X.U (X.σ s a)).pow ι := X.shiftAux_eq_of_mem_relation (pow_pair_mem_graphClosure a)

theorem rel_base_pow_finite {S : M.toSubmoduleModel.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := exists_eval_edist_lt hS zero_lt_one
  have hEdistNeTop : edist S (e.eval X.U) ≠ ∞ := (he.trans ENNReal.one_lt_top).ne
  rw [← e.eval_const_eq_pow]
  constructor
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hEdistNeTop (SubmoduleMetric.rel_le_edist _ _),
      e.rel_eval_ne_top fun a => (X.fin a).1⟩) (M.rel_triangle _ _ _)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e.rel_eval_ne_top fun a => (X.fin a).2,
      ne_top_of_le_ne_top hEdistNeTop (SubmoduleMetric.rel_le_edist_swap _ _)⟩) (M.rel_triangle _ _ _)

theorem rel_shifted_base_pow {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.rel_pow_eq_card_mul, X.rel_shift_origin s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]

def pairModel2 : MeasuredLattice.{u} R where
  toStrictMeasuredSystem := M
  o := X.U X.o
  L := X.L
  base_mem_closed _ _ := pow_pair_mem_graphClosure X.o
  fin _ h := X.rel_base_pow_finite h
  inf_comap_int_mem t _ h _ h' := inf_comap_mem_graphClosure t h h'
  map3 t _ h _ h' := map_sup_mem_graphClosure t h h'
  map_mem' _ s htSpec :=
    ⟨fun _ h => map_mem_graphClosure (isRightInvertible_iff_exists_mul.2 ⟨s, htSpec⟩) h, fun _ h => comap_mem_graphClosure_of_leftInverse htSpec h⟩
  isClosed2 _ h _ h' := blockSum_mem_graphClosure h h'
  closed _ _ h hlim := isClosed_generated.mem_of_tendsto (SubmoduleMetric.tendsto_iff_rel_add_rel.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.shiftAux_add s t
  shift5 s _ _ S T := (X.isom s).rel_eq_of_mem_graphClosure (X.shiftAux_mem_relation s S) (X.shiftAux_mem_relation s T)
  shift_closed s _ _ hs :=
    ⟨le_of_mem_graphClosure (X.chain s hs) (X.shiftAux_mem_relation s ⟨_, pow_pair_mem_graphClosure X.o⟩),
      (congrArg (M.rel · _) (X.shiftAux_generator_pow s X.o)).trans (X.rel_shifted_base_pow hs)⟩
  shift_mul s _ _ _ _ t S B := X.shiftAux_eq_of_mem_relation (map_sup_mem_graphClosure t (X.shiftAux_mem_relation s S) (X.shiftAux_mem_relation s B))
  mul2 s _ _ _ _ t S B := X.shiftAux_eq_of_mem_relation (inf_comap_mem_graphClosure t (X.shiftAux_mem_relation s S) (X.shiftAux_mem_relation s B))
  restrict3 r _ _ _ _ _ _ s htSpec S :=
    ⟨X.shiftAux_eq_of_mem_relation (map_mem_graphClosure (isRightInvertible_iff_exists_mul.2 ⟨s, htSpec⟩) (X.shiftAux_mem_relation r S)),
      X.shiftAux_eq_of_mem_relation (comap_mem_graphClosure_of_leftInverse htSpec (X.shiftAux_mem_relation r S))⟩
  prod2 r _ _ _ _ S B := X.shiftAux_eq_of_mem_relation (blockSum_mem_graphClosure (X.shiftAux_mem_relation r S) (X.shiftAux_mem_relation r B))

theorem pairModel_level_pow (φ : ℝ) (ι : Type) [Fintype ι] : X.pairModel2.shiftedBase φ ι = (X.U (X.σ (-φ) X.o)).pow ι :=
  X.shiftAux_generator_pow (-φ) X.o

theorem gen : X.pairModel2.GeneratesByApproximation X.U :=
  ⟨fun a => eval_pair_mem_graphClosure (.gen a), fun _ _ _ hS _ hε => exists_eval_edist_lt hS hε⟩

theorem pairModel_shift_generator (s : ℝ) (a : A) (h : X.U a ∈ X.pairModel2.L Unit) :
    (X.pairModel2.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := X.shiftAux_eq_of_mem_relation (eval_pair_mem_graphClosure (.gen a))

theorem tendsto_rel_pow_sum_zero {α : Type} {l : Filter α} {V V' : α → M.toSubmoduleModel.Sub Unit}
    (h : ∀ a, M.ControlledApprox l (fun _ => X.U a) V) (h' : ∀ a, M.ControlledApprox l V' fun _ => X.U a) {S : M.toSubmoduleModel.Sub ι}
    (hS : S ∈ X.L ι) : Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := exists_eval_edist_lt hS (ENNReal.half_pos hε.ne')
  have hlim : Tendsto (fun x => M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) l (𝓝 0) := by
    simpa only [eval_const_eq_pow, add_zero] using Tendsto.add (e.controlledApprox_eval (V := fun x _ => V x) h)
      (e.controlledApprox_eval (U := fun x _ => V' x) h')
  refine (ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε.ne')).mono fun x hx => ?_
  calc _ ≤ M.rel S (e.eval X.U) + M.rel (e.eval X.U) ((V x).pow ι) +
        (M.rel ((V' x).pow ι) (e.eval X.U) + M.rel (e.eval X.U) S) :=
        add_le_add (M.rel_triangle _ _ _) (M.rel_triangle _ _ _)
    _ = edist S (e.eval X.U) + (M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) := by
        rw [SubmoduleMetric.edist_eq_rel_add_rel]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add he.le hx
    _ = ε := ENNReal.add_halves ε

theorem pairModel_property (h : ∀ a, M.ControlledApprox atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.ControlledApprox atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.pairModel2.ShiftChainCondition where
  chain s hs _ _ S := le_of_mem_graphClosure (X.chain s hs) (X.shiftAux_mem_relation s S)
  tails S hS := by
    simp only [pairModel_level_pow, neg_neg]
    exact X.tendsto_rel_pow_sum_zero h h' hS
end ShiftGeneratorData

end AuxiliaryTheory
