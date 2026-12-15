/- Reading edition
Extends a shift-compatible correspondence between generating families to submodules using
joins with shifted units, proving uniqueness and compatibility with order, shifts and
matrix images.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportI
public import P.Auxiliary.C.ClosedEvaluationCorrespondence

@[expose] public section

open Filter Topology
open scoped ENNReal AuxiliaryTheory.SubmoduleMetric
noncomputable section
namespace AuxiliaryTheory.ShiftedCorrespondence
open Closed2 BlockExpr

variable {T : Closed2} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

theorem joinShiftedUnit_mem_lattice (φ : ℝ) (hS : S ∈ T.C ι) : T.joinShiftedUnit φ S ∈ T.L ι := T.supShiftedOriginMem φ S hS

theorem joinShiftedUnit_absorb {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.joinShiftedUnit φ (T.joinShiftedUnit φ' S) = T.joinShiftedUnit φ S := by
  rw [joinShiftedUnit, joinShiftedUnit, joinShiftedUnit, sup_assoc, sup_eq_right.2 (shift_antitone h base_pow_mem_closed)]

theorem join_shifted_unit_sup (φ : ℝ) (S X : T.Sub ι) : T.joinShiftedUnit φ (S ⊔ X) = T.joinShiftedUnit φ S ⊔ T.joinShiftedUnit φ X := sup_sup_distrib_right _ _ _

theorem joinShiftedUnit_map (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.joinShiftedUnit φ (S.map t) = (T.joinShiftedUnit φ S).map t ⊔ T.scale2 φ (T.o.pow κ) := by
  have le : (T.scale2 φ (T.o.pow ι)).map t ≤ T.scale2 φ (T.o.pow κ) := by
    rw [← shift_map φ t base_pow_mem_closed]
    exact (shift_le_shift_iff φ (T.mapMem t _ base_pow_mem_closed) base_pow_mem_closed).2 (SubmoduleModel.Sub.map_pow_le t _)
  rw [joinShiftedUnit, joinShiftedUnit, SubmoduleModel.Sub.map_sup2, sup_assoc, sup_eq_right.2 le]

theorem join_shifted_unit_blockSum (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.joinShiftedUnit φ (S.blockSum B) = (T.joinShiftedUnit φ S).blockSum (T.joinShiftedUnit φ B) := by
  rw [joinShiftedUnit, joinShiftedUnit, joinShiftedUnit, SubmoduleModel.Sub.prod_sup, SubmoduleModel.Sub.pow_sum_eq_block_sum, shift_blockSum φ base_pow_mem_closed base_pow_mem_closed]

theorem joinShiftedUnit_tensorPow (φ t : ℝ) (hS : S ∈ T.C ι) : T.joinShiftedUnit φ (T.scale2 t S) = T.scale2 t (T.joinShiftedUnit (φ - t) S) := T.tensorPow_limit_sup_shiftedBase t φ S hS

theorem limit_eval_mem_lattice (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → BlockExpr ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
  T.closed _ S (fun n => T.toMeasuredLattice.eval_mem2 hU (e n)) (SubmoduleMetric.tendsto_iff_rel_add_rel.1 h)

theorem mem_generated_closure (gen : T.toMeasuredLattice.GeneratesByApproximation U) (hS : S ∈ T.L ι) : S ∈ valClosure (M := T.toStrictMeasuredSystem) U ι := by
  choose e he using fun n : ℕ => gen.2 ι S hS (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine mem_generated_iff_tendsto.2 ⟨e, SubmoduleMetric.tendsto_iff_rel_add_rel.2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => (add_comm _ _).trans_le (he n).le

theorem eval_shift (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : BlockExpr ℤ A ι) :
    (e.eval fun a => T.scale2 t (U a)) = T.scale2 t (e.eval U) := by
  have mem : ∀ {ι : Type} [Fintype ι] (e : BlockExpr ℤ A ι), e.eval U ∈ T.C ι := fun e =>
    T.closure3 _ (T.toMeasuredLattice.eval_mem2 hU e)
  induction e with
  | gen a => rfl
  | blockSum e e' ih ih' => rw [eval, eval, ih, ih', shift_blockSum t (mem e) (mem e')]
  | map p _ e ih => rw [eval, eval, ih, shift_map t p (mem e)]
  | infComap p e e' ih ih' => rw [eval, eval, ih, ih', shift_inf_comap t p (mem e) (mem e')]

theorem tendsto_eval_shift (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → BlockExpr ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.scale2 t (U a)) atTop (𝓝 (T.scale2 t S)) := by
  have hS := T.closure3 _ (limit_eval_mem_lattice hU h)
  refine SubmoduleMetric.tendsto_iff_rel_add_rel.2 ((SubmoduleMetric.tendsto_iff_rel_add_rel.1 h).congr fun n => ?_)
  have he := T.closure3 _ (T.toMeasuredLattice.eval_mem2 hU (e n))
  rw [eval_shift hU, rel_tensor_self t he hS, rel_tensor_self t hS he]

variable (U V) in
structure ShiftCompatibleCorrespondence : Prop where
  gen : T.toMeasuredLattice.GeneratesByApproximation U
  mem : ∀ a, V a ∈ T.L Unit
  isom : PreservesEvalRelations (M := T.toStrictMeasuredSystem) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.scale2 t (U a) ∧ V a' = T.scale2 t (V a)

namespace ShiftCompatibleCorrespondence
variable (c : ShiftCompatibleCorrespondence U V)
include c

theorem exists_snd_of_mem_generated (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exists_snd_of_mem_generated (mem_generated_closure c.gen hS)
  obtain ⟨e, -, he⟩ := mem_graphClosure_iff_tendsto.1 h
  exact ⟨S', limit_eval_mem_lattice c.mem he, h⟩

theorem base_pow_pair_mem : (T.o.pow ι, T.o.pow ι) ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι := by
  obtain ⟨a, h, h'⟩ := c.base
  simpa only [h, h'] using pow_pair_mem_graphClosure (M := T.toStrictMeasuredSystem) (ι := ι) (U := U) (V := V) a

theorem shift_pair_mem (t : ℝ) (h : (S, S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι) :
    (T.scale2 t S, T.scale2 t S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι := by
  choose σ hU hV using c.shift t
  obtain ⟨e, h₁, h₂⟩ := mem_graphClosure_iff_tendsto.1 h
  refine mem_graphClosure_iff_tendsto.2 ⟨fun n => (e n).mapGenerators σ, ?_, ?_⟩
  · simpa only [eval_mapGenerators, Function.comp_def, hU] using tendsto_eval_shift c.gen.1 t h₁
  · simpa only [eval_mapGenerators, Function.comp_def, hV] using tendsto_eval_shift c.mem t h₂

theorem join_shifted_unit_pair_mem (φ : ℝ) (h : (S, S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι) :
    (T.joinShiftedUnit φ S, T.joinShiftedUnit φ S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι := sup_mem_graphClosure h (c.shift_pair_mem φ c.base_pow_pair_mem)
end ShiftCompatibleCorrespondence

variable (U V) in
structure Corresponds2 (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  joinShiftedUnit : ∀ φ, (T.joinShiftedUnit φ S, T.joinShiftedUnit φ S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι

namespace Corresponds2

theorem refl2 (gen : T.toMeasuredLattice.GeneratesByApproximation U) (hS : S ∈ T.C ι) : Corresponds2 U U S S :=
  ⟨hS, hS, fun φ => mem_generated_closure gen (joinShiftedUnit_mem_lattice φ hS)⟩

theorem sup2 (h : Corresponds2 U V S S') (h' : Corresponds2 U V X X') : Corresponds2 U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
    rw [join_shifted_unit_sup, join_shifted_unit_sup]
    exact sup_mem_graphClosure (h.joinShiftedUnit φ) (h'.joinShiftedUnit φ)⟩

theorem blockSum (h : Corresponds2 U V S S') (h' : Corresponds2 U V B B') : Corresponds2 U V (S.blockSum B) (S'.blockSum B') :=
  ⟨T.sumMem _ h.left _ h'.left, T.sumMem _ h.right _ h'.right, fun φ => by
    rw [join_shifted_unit_blockSum, join_shifted_unit_blockSum]
    exact blockSum_mem_graphClosure (h.joinShiftedUnit φ) (h'.joinShiftedUnit φ)⟩
end Corresponds2

namespace ShiftCompatibleCorrespondence
variable (c : ShiftCompatibleCorrespondence U V)
include c

theorem of_pair_mem (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : (S, S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι) :
    Corresponds2 U V S S' := ⟨hS, hS', fun φ => c.join_shifted_unit_pair_mem φ h⟩

theorem generators_correspond (a : A) : Corresponds2 U V (U a) (V a) :=
  c.of_pair_mem (T.closure3 _ (c.gen.1 a)) (T.closure3 _ (c.mem a)) (eval_pair_mem_graphClosure (.gen a))

theorem corresponding_base_pow : Corresponds2 U V (T.o.pow ι) (T.o.pow ι) := c.of_pair_mem base_pow_mem_closed base_pow_mem_closed c.base_pow_pair_mem

theorem exists_corresponding (hS : S ∈ T.C ι) : ∃ S', Corresponds2 U V S S' := by
  choose W mem hW using fun n : ℕ => c.exists_snd_of_mem_generated (joinShiftedUnit_mem_lattice n hS)
  obtain ⟨S', hS', e⟩ := T.limit W mem fun n => by
    have h := c.join_shifted_unit_pair_mem n (hW (n + 1))
    rw [joinShiftedUnit_absorb (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.unique2 (hW n) h
  refine ⟨S', hS, hS', fun φ => ?_⟩
  have h := c.join_shifted_unit_pair_mem φ (hW ⌈φ⌉₊)
  rwa [← e, ← joinShiftedUnit, joinShiftedUnit_absorb (Nat.le_ceil φ), joinShiftedUnit_absorb (Nat.le_ceil φ)] at h

theorem rel_eq_of_mem_graphClosure (h : Corresponds2 U V S S') (h' : Corresponds2 U V X X') : T.rel S' X' = T.rel S X :=
  tendsto_nhds_unique (tendsto_rel_joinShiftedUnit h.right h'.right)
    ((tendsto_rel_joinShiftedUnit h.left h'.left).congr fun φ => (c.isom.rel_eq_of_mem_graphClosure (h.joinShiftedUnit φ) (h'.joinShiftedUnit φ)).symm)

theorem app_le_app_iff (h : Corresponds2 U V S S') (h' : Corresponds2 U V X X') : S' ≤ X' ↔ S ≤ X :=
  ⟨fun le => T.strict (c.rel_eq_of_mem_graphClosure h h' ▸ T.rel_eq_zero_of_le le), fun le => T.strict (c.rel_eq_of_mem_graphClosure h h' ▸ T.rel_eq_zero_of_le le)⟩

theorem unique2 (h : Corresponds2 U V S S') (h' : Corresponds2 U V S X') : S' = X' :=
  le_antisymm ((c.app_le_app_iff h h').2 le_rfl) ((c.app_le_app_iff h' h).2 le_rfl)

theorem corresponding_map (t : Matrix κ ι ℤ) (h : Corresponds2 U V S S') : Corresponds2 U V (S.map t) (S'.map t) :=
  ⟨T.mapMem t _ h.left, T.mapMem t _ h.right, fun φ => by
    rw [joinShiftedUnit_map, joinShiftedUnit_map]
    exact map_sup_mem_graphClosure t (h.joinShiftedUnit φ) (c.shift_pair_mem φ c.base_pow_pair_mem)⟩

theorem corresponding_shift (t : ℝ) (h : Corresponds2 U V S S') : Corresponds2 U V (T.scale2 t S) (T.scale2 t S') :=
  ⟨T.tensorPow_mem t _ h.left, T.tensorPow_mem t _ h.right, fun φ => by
    rw [joinShiftedUnit_tensorPow φ t h.left, joinShiftedUnit_tensorPow φ t h.right]
    exact c.shift_pair_mem t (h.joinShiftedUnit _)⟩

theorem comp_reindex {f : A → A} {S'' : T.Sub ι} (h : Corresponds2 U (U ∘ f) S S') (h' : Corresponds2 U V S' S'') :
    Corresponds2 U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.graphClosure_comp_reindex (h.joinShiftedUnit φ) (h'.joinShiftedUnit φ)⟩

theorem corresponding_inf_comap (jet_block_map_eq_top : ∀ Y' ∈ T.C ι, ∃ Y, Corresponds2 U V Y Y') (t : Matrix κ ι ℤ) (h : Corresponds2 U V S S')
    (h' : Corresponds2 U V B B') : Corresponds2 U V (S ⊓ B.comap2 t) (S' ⊓ B'.comap2 t) := by
  have key : ∀ {Y Y' : T.Sub ι}, Corresponds2 U V Y Y' → (Y' ≤ S' ⊓ B'.comap2 t ↔ Y ≤ S ⊓ B.comap2 t) := fun hY => by
    rw [le_inf_iff, le_inf_iff, ← SubmoduleModel.Sub.map_le_iff_le_comap2, ← SubmoduleModel.Sub.map_le_iff_le_comap2, c.app_le_app_iff hY h,
      c.app_le_app_iff (c.corresponding_map t hY) h']
  obtain ⟨Y, hY⟩ := jet_block_map_eq_top _ (T.inf_comap t _ h.right _ h'.right)
  obtain ⟨Z', hZPrimeSpec⟩ := c.exists_corresponding (T.inf_comap t _ h.left _ h'.left)
  rwa [← le_antisymm ((key hY).1 le_rfl) ((c.app_le_app_iff hZPrimeSpec hY).1 ((key hZPrimeSpec).2 le_rfl))]

open Classical in
def map_mem2 (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.exists_corresponding h).choose else S

theorem corresponding_image (hS : S ∈ T.C ι) : Corresponds2 U V S (c.map_mem2 S) := by
  rw [map_mem2, dite_eq_left hS]
  exact (c.exists_corresponding hS).choose_spec

theorem image_eq2 (h : Corresponds2 U V S S') : c.map_mem2 S = S' := c.unique2 (c.corresponding_image h.left) h
end ShiftCompatibleCorrespondence

end AuxiliaryTheory.ShiftedCorrespondence
