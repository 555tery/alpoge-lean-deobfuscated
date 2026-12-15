/- Reading edition
Derives measured realizations from nested power bounds, identifies volumes and relative
values with scheme evaluations, and establishes scaling laws and a path replacement
estimate.
-/

module

public import P.Auxiliary.R.RealizationsOfHeightFunctionals
import P.Auxiliary.N.NestedPowerBoundRealization
import P.Auxiliary.S.ScalarMultiplesAndEigenSubsystems

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}

theorem nonempty_realization (hQ : ChainClosure Q) (h : importedIsModel Q J Δ) (hf : NestedPowerBound Q J f) :
    Nonempty (Realization Q f) :=
  (hf.toShiftData2 hQ h).exists_realization_of_equivalence.map NestedPowerBound.toNestedRealization

namespace Realization
variable (R : Realization Q f) (hQ : ChainClosure Q)
theorem U_mem_lattice {x : PartitionPath N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [Closed2.shift_zero (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem volume_shift_U {x : PartitionPath N} (hx : Q x) (hf : BoxEstimates Q f) (ϑ : ℝ) :
    R.T.toMeasuredLattice.volume3 (R.T.scale2 (-ϑ) (R.U x)) = ϑ := by
  have := R.value (Scheme2.diagonal2 (fun _ : Unit => x) fun _ => ϑ) (Scheme2.isStandard_diagonal (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [Scheme2.diagonal2, SubmoduleModel.Sub.span_one_unit] using this
private theorem volume_sup_shift_U {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toMeasuredLattice.volume3 (R.T.scale2 (-β) (R.U x) ⊔ R.T.scale2 (-β') (R.U x')) =
        f (Scheme2.eq_zero_of_zsmul_eq_zero x β x' β') := by
  rw [← R.value _ (Scheme2.admissible_weighted_pair hx hx' β β'), SubmoduleModel.Sub.span_bool_eq_sup]
  exact congrArg _ (congrArg₂ _ (SubmoduleModel.Sub.mapVector_one _).symm (SubmoduleModel.Sub.mapVector_one _).symm)
theorem rel_U_level {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : BoxEstimates Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.scale2 (-ϑ) (R.U x'))).toReal = f (Scheme2.pair2 x x' ϑ) - ϑ := by
  have := R.volume_sup_shift_U hx hx' 0 ϑ
  rw [neg_zero, Closed2.shift_zero (R.mem x hx)] at this
  rw [Closed2.rel_toReal (R.U_mem_lattice hx) (Closed2.shift_mem_lattice _ (R.U_mem_lattice hx')), this, R.volume_shift_U hx' hf]
  rfl
private theorem lattice_rel_shift_U {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : BoxEstimates Q f) (r : ℝ) :
    ValuedLattice.rel (⟨_, R.U_mem_lattice hx⟩ : R.T.L Unit) (ShiftValuedLattice.shift r ⟨_, R.U_mem_lattice hx'⟩) =
        f (Scheme2.pair2 x x' r) - r := by
  have e : (ShiftValuedLattice.shift r ⟨_, R.U_mem_lattice hx'⟩ : R.T.L Unit) = ⟨_, Closed2.shift_mem_lattice (-r)
      (R.U_mem_lattice hx')⟩ :=
    Subtype.ext ((R.T.tensorPowEqShift (-r) ⟨_, R.U_mem_lattice hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := ValuedLattice.val_sup_add_val_inf2 (⟨_, R.U_mem_lattice hx⟩ : R.T.L Unit) ⟨_,
      Closed2.shift_mem_lattice (-r) (R.U_mem_lattice hx')⟩
  rw [← R.rel_U_level hx hx' hf, Closed2.rel_toReal (R.U_mem_lattice hx) (Closed2.shift_mem_lattice _
      (R.U_mem_lattice hx')), e, ValuedLattice.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
private theorem integrable_rel_of_gaussian_bound {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : BoxEstimates Q f) {d : ℝ}
    (h : ∀ r, f (Scheme2.pair2 x x' r) - r ≤ gaussianHinge d r) : IntegrableOn (fun r =>
      ValuedLattice.rel (⟨_, R.U_mem_lattice hx⟩ : R.T.L Unit) (ShiftValuedLattice.shift r ⟨_, R.U_mem_lattice hx'⟩)) (Set.Ioi 0) := by
  simp only [R.lattice_rel_shift_U hx hx' hf]
  refine integrableOn_of_le_gaussianHinge (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.le_value_tower hx hx' r)) h
  simp only [← R.rel_U_level hx hx' hf]
  exact ENNReal.toReal_mono (Closed2.rel_ne_top_of_mem_lattice (R.U_mem_lattice hx) (Closed2.shift_mem_lattice _ (R.U_mem_lattice hx')))
    (R.T.rel_anti_right _ (Closed2.shift_antitone (neg_le_neg hr) (R.mem x' hx')))
include hQ in
theorem exists_point_of_gaussian_bound (hf : BoxEstimates Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → PartitionPath.Comparable3 I x x' →
      f (Scheme2.pair2 x x' ϑ) ≤ ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ) {x : PartitionPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toMeasuredLattice.volume3 (R.U x) = 0 := by
  have e : (ShiftValuedLattice.base : R.T.L Unit) = ⟨_, R.U_mem_lattice hQ.zero⟩ :=
    Subtype.ext ((SubmoduleModel.Sub.pow_unit _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.U_mem_lattice hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := Closed2.shift_antitone (neg_nonpos.2 hs) (R.mem x hx)
    rwa [Closed2.shift_zero (R.mem x hx), R.T.tensorPowEqShift (-s) ⟨_, R.U_mem_lattice hx⟩, neg_neg] at this
  · exact e ▸ R.integrable_rel_of_gaussian_bound hx hQ.zero hf fun r => (hQ.tower_zero_bounds hp hx r).1
  · exact e ▸ R.integrable_rel_of_gaussian_bound hQ.zero hx hf fun r => (hQ.tower_zero_bounds hp hx r).2
  · simpa only [neg_zero, Closed2.shift_zero (R.mem x hx)] using R.volume_shift_U hx hf 0
include hQ in
theorem exists_point_of_nested_bound (h : importedIsModel Q J Δ) (hf : NestedPowerBound Q J f) {x : PartitionPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toMeasuredLattice.volume3 (R.U x) = 0 :=
  R.exists_point_of_gaussian_bound hQ hf.additionLawsExistIff (hf.tower_height_le h) hx
include hQ in
private theorem volume_join_shifted_unit_eq {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Scheme2 N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toMeasuredLattice.volume3 (R.T.joinShiftedUnit φ (SubmoduleModel.Sub.span_bounded_elements_eq_top s.v fun i =>
        R.T.scale2 (-s.β i) (R.U (s.x i)))) = f (s.joinShiftedUnit φ) := by
  rw [← R.value _ (Scheme2.admissible_append_identity hQ.zero hx φ), Closed2.joinShiftedUnit,
      Closed2.shift_pow _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← SubmoduleModel.Sub.span_one_eq_pow, ← SubmoduleModel.Sub.columnSpan_fromCols]
  congr 2
  funext i
  cases i <;> simp [Scheme2.joinShiftedUnit, R.U_zero]
include hQ in
theorem volume_span_shift_scale {integerShift : Type} (x x' : integerShift → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.topPath ∧ x' a = PartitionPath.topPath) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → integerShift) (β : κ → ℝ),
      HasStandardBasisColumns v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (hWitness : IsRightInvertible v) (a : κ → integerShift) (β : κ → ℝ) :
    R.T.toMeasuredLattice.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.T.scale2 (c * β i) (R.U (x' (a i)))) =
      c * R.T.toMeasuredLattice.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i =>
          R.T.scale2 (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.toMeasuredLattice.combine_mem hWitness fun i => Closed2.shift_mem_lattice (β i) (R.U_mem_lattice (hx (a i)))
  have hL' := R.T.toMeasuredLattice.combine_mem hWitness fun i => Closed2.shift_mem_lattice (c * β i) (R.U_mem_lattice (hx' (a i)))
  refine tendsto_nhds_unique ((Closed2.tendsto_volume_joinShiftedUnit hL').comp (tendsto_id.const_mul_atTop hc))
    (((Closed2.tendsto_volume_joinShiftedUnit hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.volume_join_shifted_unit_eq hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.volume_join_shifted_unit_eq hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (Scheme2.admissible_append_identity (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, Scheme2.joinShiftedUnit]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
theorem exists_lifted_group_action (hf : BoxEstimates Q f) :
    ∃ a : R.T.GroupAction2 (finiteRenamingGroup N), ∀ (g : finiteRenamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.exists_lifted_group_action _ R.gen
    (fun (g : finiteRenamingGroup N) (p : {x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α hWitness => by
      simpa only [one_mul] using R.volume_span_shift_scale hQ (fun p : {x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, PartitionPath.move_zero _⟩ 1
        (fun v a β hWitness => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, hWitness⟩ g.2)
        one_pos v hWitness (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (Closed2.shift_zero (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [PartitionPath.move_zero]
      exact (Closed2.shift_zero (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t + p.2), Closed2.shift_add5 _ _ (R.mem _ p.1.2),
      fun g => Closed2.shift_add5 _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [Closed2.shift_zero (R.mem _ hx), Closed2.shift_zero (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)

section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : Scheme2 N Unit Bool, s.IsStandard Q → (s.scaleColumn true q t).IsStandard Q → f (s.scaleColumn true q t) = f s)
include H
private theorem volume_sup_smul_shift_eq {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toMeasuredLattice.volume3 (R.T.scale2 (-β) (R.U x) ⊔ (R.T.scale2 (-(β' + t)) (R.U x')).smul q) =
      R.T.toMeasuredLattice.volume3 (R.T.scale2 (-β) (R.U x) ⊔ R.T.scale2 (-β') (R.U x')) := by
  have hs := Scheme2.admissible_weighted_pair hx hx' β β'
  have hs' : ((Scheme2.eq_zero_of_zsmul_eq_zero x β x' β').scaleColumn true q t).IsStandard Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.volume_sup_shift_U hx hx', ← H _ hs hs', ← R.value _ hs', SubmoduleModel.Sub.span_bool_eq_sup,
      SubmoduleModel.Sub.smul_eq_map_smul_one, ← SubmoduleModel.Sub.mapVector_const_eq_map_smul_one]
  simp [Scheme2.scaleColumn, Scheme2.eq_zero_of_zsmul_eq_zero, SubmoduleModel.Sub.mapVector_one]
include hQ
private theorem is_eigen_U {x : PartitionPath N} (hx : Q x) : R.T.IsEigen q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.U_mem_lattice hx
  have hA := Closed2.smul_mem_C q (R.T.tensorPow_mem (-t) _ hC)
  have h₁ : (R.T.scale2 (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.volume_sup_smul_shift_eq H hx hx 0 0
    rw [neg_zero, zero_add, Closed2.shift_zero hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (Closed2.eq_of_le_of_volume_ge hL
      (R.T.map3 _ _ (Closed2.shift_mem_lattice _ hL) _ hL) le_sup_right e.le).ge
  have h₂ : R.U x ≤ (R.T.scale2 (-t) (R.U x)).smul q := Closed2.le_of_le_joinShiftedUnit hC hA fun φ => by
    have e := R.volume_sup_smul_shift_eq H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, Closed2.shift_zero hC, R.U_zero, ← SubmoduleModel.Sub.pow_unit R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (Closed2.eq_of_le_of_volume_ge (Closed2.joinShiftedUnit_mem_lattice φ hA)
        (Closed2.joinShiftedUnit_mem_lattice φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [Closed2.shift_smul _ _ (R.T.tensorPow_mem _ _ hC), ← Closed2.shift_add5 _ _ hC, add_neg_cancel, Closed2.shift_zero hC]
private theorem smul_eq_shift_of_mem_closed {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.scale2 t S :=
  ((R.U_zero ▸ R.is_eigen_U hQ H hQ.zero : R.T.IsEigen q t R.T.o).of_generated_mem_C R.gen
    (fun p => (R.is_eigen_U hQ H p.1.2).scale2 p.2) hS).eq
end Scalar
end Realization
theorem Realization.place_tree_compatible {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization Q (Δ ℓ)) (hQ : ChainClosure Q)
    (h : importedIsModel Q J Δ) :
    R.T.isPadicScaling ℓ :=
  Closed2.prime_property (fun _ hS => R.smul_eq_shift_of_mem_closed hQ (fun s => h.transfer_prime_family_laws.prime ℓ hℓ s true) hS) hℓ
theorem Realization.is_trivial_scaling (R : Realization Q J) (hQ : ChainClosure Q) (h : importedIsModel Q J Δ) :
    R.T.isTrivialScaling := by
  intro ι _ _ S hS q hq
  rw [← SubmoduleModel.Sub.smul_eq_map_smul_one, R.smul_eq_shift_of_mem_closed hQ (fun s => h.unit s true q hq) hS, Closed2.shift_zero hS]
set_option linter.unusedVariables false in
theorem NestedPowerBound.scheme_sub_le_sum_pair (hQ : ChainClosure Q) (h : importedIsModel Q J Δ) (hf :
    NestedPowerBound Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : Scheme2 N ρ κ) (x' : κ → PartitionPath N) (hs : s.IsStandard Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (Scheme2.pair2 (s.x i) (x' i) 0) := by
  have := hf.additionLawsExistIff.height_replace_columns_le (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.additionLawsExistIff.weighted_pair_comm (hx' i) (hs.1 i), hf.additionLawsExistIff.weighted_pair_eq_tower_add
      (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (Scheme2.admissible_weighted_pair (hs.1 i) (hx' i) _ _)

end AuxiliaryTheory
