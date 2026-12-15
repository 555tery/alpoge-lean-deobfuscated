/- Reading edition
Constructs closed realizations of shift data from measured lattice models and lifts group
actions preserving the base, shifts, and prescribed matrix values.
-/

module

public import P.Auxiliary.S.ShiftDataAndRealizations
import P.Auxiliary.E.EquivariantSubmoduleCorrespondence
import P.Auxiliary.C.ClosedLatticeOfTowerLimits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem MeasuredLattice.exists_equivalent_closed_lattice (N : MeasuredLattice.{0} ℤ) (h : N.ShiftChainCondition) :
    ∃ T : Closed2, Nonempty (N.EquivariantBasisChanges T.toMeasuredLattice) :=
  (TowerCompletion.exists_measurable_rep TowerCompletion.baseSequence_antitone).elim fun r =>
      ⟨TowerCompletion.closure_subset2 r h, ⟨TowerCompletion.first_joint_of_inputs r h⟩⟩

namespace Closed2
variable {C : Closed2} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem shift_origin_pow (φ : ℝ) : C.scale2 φ (C.o.pow ι) = C.toMeasuredLattice.shiftedBase φ ι :=
    C.tensorPowEqShift φ ⟨_, C.base_mem_closed ι⟩

private theorem eq_of_join_shifted_unit_nat_eq (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.joinShiftedUnit φ S =
    C.joinShiftedUnit φ S') : S = S' :=
  le_antisymm (le_of_le_joinShiftedUnit hS hS' fun φ => h φ ▸ le_sup_left) (le_of_le_joinShiftedUnit hS' hS fun φ => h φ ▸ le_sup_left)

private theorem join_shifted_unit_shift (t φ : ℝ) (hS : S ∈ C.C ι) : C.joinShiftedUnit φ (C.scale2 t S) =
    C.scale2 t (C.joinShiftedUnit (φ - t) S) :=
  C.tensorPow_limit_sup_shiftedBase t φ S hS

private theorem join_shifted_unit_origin {φ : ℝ} (h : 0 ≤ φ) : C.joinShiftedUnit φ C.o = C.o := by
  rw [joinShiftedUnit, shift_origin_pow, sup_eq_left]
  simpa only [TowerCompletion.shiftedBase_zero, SubmoduleModel.Sub.pow_unit] using TowerCompletion.shiftedBase_antitone (N :=
      C.toMeasuredLattice) (ι := Unit) h
end Closed2

namespace ShiftData
variable {T : Type} [Preorder T] (τ : ShiftData T)

private theorem ModelRealization.exists_closed_join_representative {τ : ShiftData T} (P : τ.ModelRealization)
    {C : Closed2} (e : P.N.EquivariantBasisChanges C.toMeasuredLattice) (l : T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.Corresponds2 (P.U l ⊔ P.N.shiftedBase φ Unit) (C.joinShiftedUnit φ V) := by
  have self : ∀ φ : ℝ, e.Corresponds2 (P.U l ⊔ P.N.shiftedBase φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step : ∀ φ φ' : ℝ, φ ≤ φ' → e.Corresponds2 (P.U l ⊔ P.N.shiftedBase φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.scale2 φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').sup2 (e.corresponding_shifted_base φ)
    rwa [sup_assoc, sup_eq_right.2 (TowerCompletion.shiftedBase_antitone h), ← Closed2.shift_origin_pow] at this
  obtain ⟨V, hV, hJoinShiftedUnit⟩ := C.limit (fun n : ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).mem_hom_iff_intertwines)
    fun n => (self n).unique2 (step n (n + 1 : ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← hJoinShiftedUnit, sup_assoc, sup_eq_right.2 (Closed2.shift_antitone (Nat.le_ceil φ) Closed2.base_pow_mem_closed)] at this

theorem ModelRealization.exists_realization_of_equivalence {τ : ShiftData T} (P : τ.ModelRealization) {C :
    Closed2} (e : P.N.EquivariantBasisChanges C.toMeasuredLattice) :
    Nonempty τ.Real := by
  choose V mem hV using P.exists_closed_join_representative e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, origin2 := ?_, shift4 := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact Closed2.le_of_le_joinShiftedUnit (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho : P.U τ.o = P.N.o.pow Unit := by
      rw [← TowerCompletion.shiftedBase_zero, ← P.origin2, neg_zero]
      exact le_antisymm (P.mono (τ.le_shift_of_nonneg 0 le_rfl _)) (P.mono (τ.shift_zero_le _))
    refine Closed2.eq_of_join_shifted_unit_nat_eq (mem _) (SubmoduleModel.Sub.pow_unit C.o ▸ Closed2.base_pow_mem_closed)
        fun φ => (hV τ.o φ).unique2 ?_
    rw [ho, Closed2.joinShiftedUnit, Closed2.shift_origin_pow]
    simpa only [SubmoduleModel.Sub.pow_unit] using e.corresponding_base_pow.sup2 (e.corresponding_shifted_base (ι := Unit) φ)
  · refine Closed2.eq_of_join_shifted_unit_nat_eq (mem _) (C.tensorPow_mem _ _ (mem l)) fun φ => (hV _ φ).unique2 ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ - ϑ = φ by ring, ← neg_neg ϑ, ← C.tensorPowEqShift] at this
    rw [Closed2.join_shifted_unit_shift _ _ (mem l)]
    simpa only [neg_neg] using this
  · have hSubLemma : ∀ {M : SubmoduleModel.{0} ℤ} (U : κ → M.Sub Unit) (O : M.Sub Unit),
        (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => U i ⊔ O) ⊔ O.pow ρ =
            SubmoduleModel.Sub.span_bounded_elements_eq_top v U ⊔ O.pow ρ := fun U O => by
      rw [TowerCompletion.columnSpan_sup, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => TowerCompletion.mapVector_le_pow _ O))
    have := (MeasuredLattice.EquivariantBasisChanges.Corresponds2.columnSpan_sup v (fun i =>
        hV (l i) φ) (e.corresponding_shifted_base φ)).volume3
    simp only [Closed2.joinShiftedUnit, Closed2.shift_origin_pow] at this ⊢
    rw [← TowerCompletion.pow_shiftedBase_unit (ι := ρ), ← TowerCompletion.pow_shiftedBase_unit (ι :=
        ρ), hSubLemma, hSubLemma, TowerCompletion.pow_shiftedBase_unit, TowerCompletion.pow_shiftedBase_unit] at this
    rw [this, P.value]

namespace Real
variable {τ} (R : τ.Real)

private theorem representative_eq_of_antisymm_rel {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem span_join_shifted_unit_eq_from_cols {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.scale2 (φ i) R.C.o) :
    (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.C.joinShiftedUnit (φ i) (R.U (l i))) =
        SubmoduleModel.Sub.span_bounded_elements_eq_top (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [TowerCompletion.columnSpan_fromCols, h₁, h₂, Closed2.joinShiftedUnit, TowerCompletion.columnSpan_sup,
      SubmoduleModel.Sub.pow_unit]

private theorem volume_eq_of_r_eq {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' :
        (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toMeasuredLattice.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.U (l i)) =
        R.C.toMeasuredLattice.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (Closed2.tendsto_volume_joinShiftedUnit hl)
    ((Closed2.tendsto_volume_joinShiftedUnit hl').congr fun φ => by rw [R.value, R.value, h])
end Real

theorem Real.exists_lifted_group_action {τ : ShiftData T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.GroupAction2 Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hShiftComm : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.scale2 t (R.U (ψ g l)) := fun g t l => by
    rw [R.representative_eq_of_antisymm_rel (shift g _ l), R.shift4, neg_neg]
  have hJoinShiftedUnit : ∀ t φ l, R.C.joinShiftedUnit (φ + t) (R.C.scale2 t (R.U l)) =
      R.C.scale2 t (R.C.joinShiftedUnit φ (R.U l)) := fun t φ l => by
    rw [Closed2.join_shifted_unit_shift _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.exists_lifted_group_action (fun p : T × ℝ => R.C.joinShiftedUnit p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.representative_eq_of_antisymm_rel (one p.1)]) (fun g h p => by simp only
        [R.representative_eq_of_antisymm_rel (mul g h p.1)])
    (fun g ρ κ _ _ v α hAlpha => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.span_join_shifted_unit_eq_from_cols v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.shift4, neg_neg, R.origin2]
      have e₂ := R.span_join_shifted_unit_eq_from_cols v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, hShiftComm, R.representative_eq_of_antisymm_rel (base g), R.origin2]
      rw [e₁, e₂]
      exact R.volume_eq_of_r_eq _ (e₂ ▸ R.C.toMeasuredLattice.combine_mem hAlpha fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toMeasuredLattice.combine_mem hAlpha fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.origin2, Closed2.join_shifted_unit_origin le_rfl], fun g => by
      simp only [R.representative_eq_of_antisymm_rel (base g), R.origin2, Closed2.join_shifted_unit_origin le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.shift4, neg_neg, hJoinShiftedUnit],
        fun g => by simp only [hShiftComm, hJoinShiftedUnit]⟩
  refine ⟨a, fun g l => Closed2.eq_of_join_shifted_unit_nat_eq (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), Closed2.joinShiftedUnit, Closed2.joinShiftedUnit,
      a.sup g _ (R.mem l) _ (R.C.tensorPow_mem _ _ Closed2.base_pow_mem_closed),
    a.scale2 g _ _ Closed2.base_pow_mem_closed, a.o]
end ShiftData

end AuxiliaryTheory
