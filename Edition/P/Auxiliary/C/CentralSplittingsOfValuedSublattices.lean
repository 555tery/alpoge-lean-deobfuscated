/- Reading edition
Studies complementary pairs splitting every sublattice element, proves closure properties
of central elements and represents them by measurable cells under a closure hypothesis.
-/

module

public import P.Auxiliary.B.BooleanPrimeIdealMeasureRepresentation

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace AuxiliaryTheory.MeasureLatticeRepresentation
variable {L : Type*} [CompleteValuedLattice L] {K : Sublattice L}

structure HasUniversalOppositesForFixedPoints (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

theorem split_iff_val_add {S e e' : L} (h : Disjoint e e') : S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  have add := ValuedLattice.val_sup_add_val_inf2 (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, CompleteValuedLattice.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (ValuedLattice.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) e.le).symm⟩

namespace HasUniversalOppositesForFixedPoints
variable {e e' f f' : L}

theorem symm (h : HasUniversalOppositesForFixedPoints K e e') : HasUniversalOppositesForFixedPoints K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : HasUniversalOppositesForFixedPoints K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem le_compl_of_disjoint (h : HasUniversalOppositesForFixedPoints K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right

theorem compl_unique (h : HasUniversalOppositesForFixedPoints K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine ValuedLattice.eq_of_le_of_val_le (h.le_compl_of_disjoint hf c.disjoint.symm) ?_
  have h₁ := ValuedLattice.val_sup_add_val_inf2 e f
  have h₂ := ValuedLattice.val_sup_add_val_inf2 e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith

theorem lower_left_trace_eq_zero (h : HasUniversalOppositesForFixedPoints K e e') (g :
    HasUniversalOppositesForFixedPoints K f f') (le : e ≤ f) : f' ≤ e' :=
  h.le_compl_of_disjoint g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem sup_inf_distrib (h : HasUniversalOppositesForFixedPoints K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) :
    (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split : S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem inf2 (h : HasUniversalOppositesForFixedPoints K e e') (g : HasUniversalOppositesForFixedPoints K f f') :
    HasUniversalOppositesForFixedPoints K (e ⊓ f) (e' ⊔ f') := by
  have part : (e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.sup_inf_distrib h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut : ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top : ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm

theorem sup2 (h : HasUniversalOppositesForFixedPoints K e e') (g : HasUniversalOppositesForFixedPoints K f f') :
    HasUniversalOppositesForFixedPoints K (e ⊔ f) (e' ⊓ f') := (h.symm.inf2 g.symm).symm

theorem iSup_of_monotone (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n,
    HasUniversalOppositesForFixedPoints K (e n) (e' n))
    (mono : Monotone e) : HasUniversalOppositesForFixedPoints K (⨆ n, e n) (⨅ n, e' n) := by
  have anti : Antitone e' := fun m n l => (h m).lower_left_trace_eq_zero (h n) (mono l)
  have compl : IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, CompleteValuedLattice.inf_iSup_directed mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [CompleteValuedLattice.sup_iInf_directed anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (split_iff_val_add compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((CompleteValuedLattice.tendsto_val_iSup mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((CompleteValuedLattice.tendsto_val_iInf anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [ValuedLattice.valDist_of_le (iInf_le e' n)]; linarith⟩
  · have up := CompleteValuedLattice.tendsto_val_iSup (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := CompleteValuedLattice.tendsto_val_iInf (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [CompleteValuedLattice.inf_iSup_directed mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (split_iff_val_add (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end HasUniversalOppositesForFixedPoints

def centerIdeal (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', HasUniversalOppositesForFixedPoints K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.sup2 g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.inf2 g⟩

theorem iInf_mem_center_of_antitone (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ centerIdeal K)
    (anti : Antitone e) : ⨅ n, e n ∈ centerIdeal K := by
  choose e' he using h
  exact ⟨_, (HasUniversalOppositesForFixedPoints.iSup_of_monotone closed (fun n => (he n).symm) fun m n l =>
      (he n).lower_left_trace_eq_zero (he m) (anti l)).symm⟩

theorem exists_cell_decomposition.{u} {L : Type u} [CompleteValuedLattice L] {K : Sublattice L} (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : MeasureLattice Ω L),
      (∀ e ∈ centerIdeal K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.IsCellSplit S := by
  let _ : BoundedOrder (centerIdeal K) := Subtype.boundedOrder ⟨_, (HasUniversalOppositesForFixedPoints.top hb ht).symm⟩
      ⟨_, HasUniversalOppositesForFixedPoints.top hb ht⟩
  let _ : DistribLattice (centerIdeal K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.sup_inf_distrib hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have : ComplementedLattice (centerIdeal K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (centerIdeal K)
  let ι : BoundedLatticeHom (centerIdeal K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := exists_measureLattice_of_boolean (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, HasUniversalOppositesForFixedPoints.iSup_of_monotone closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, measurableSet_basicSet (⟨e, he⟩ : centerIdeal K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.cell_isCompl hE
  rw [h₁, h₂] at compl ⊢
  exact he.compl_unique hf.mem compl ▸ he.cut S hS

end AuxiliaryTheory.MeasureLatticeRepresentation
