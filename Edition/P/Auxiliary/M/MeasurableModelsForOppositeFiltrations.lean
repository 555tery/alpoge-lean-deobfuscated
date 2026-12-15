/- Reading edition
Combines countable approximations of filtration steps with measurable cell representations
to realize compatible opposite filtrations as level sets of coordinate functions and their
negatives.
-/

module

public import P.Auxiliary.C.CentralSplittingsOfValuedSublattices

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.MeasureLatticeRepresentation
variable {L : Type*} [CompleteValuedLattice L]

theorem iInf_step_of_tendsto_below (x : Filtration2 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a) (lim : Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)

theorem iSup_step_of_tendsto_above (x : Filtration2 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n) (lim : Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)

theorem iInf_rat_step_below (x : Filtration2 L) (a : ℝ) : ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)

theorem iInf_nat_step_eq_bot (x : Filtration2 L) : ⨅ n : ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)

theorem iSup_neg_nat_step_eq_top (x : Filtration2 L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))

theorem step_mem_center_of_opposite {K : Sublattice L} (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) {x x' :
    Filtration2 L} (h : Filtration2.IsOpposite x x')
    (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K) (eval_pairing_cancels : ∀ S ∈ K, Filtration2.IsCellSplit x x' S) (a : ℝ) :
    x.step a ∈ centerIdeal K := by
  have dense : Dense {t | 0 < x.extendedGroupLaw {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← iInf_step_of_tendsto_below x (fun n => (mem n).1) lim]
  refine iInf_mem_center_of_antitone closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null : x.extendedGroupLaw {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.isCompl_step_of_no_atom null, fun S hS => (h.isCellSplit_iff S).1 (eval_pairing_cancels S hS) _ null⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : MeasureLattice Ω L)

theorem cell_iInter2 {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.cell_iInter fun n => hE _, ← he.iInf_comp]

theorem measure_eq_zero_of_cell_eq_bot {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.valCell E hE, h, CompleteValuedLattice.val_bot])

theorem cell_eq_compl_of_isCompl {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have h₁ : C.ν (E ∩ F) = 0 := measure_eq_zero_of_cell_eq_bot C (hE.inter hF) (by rw [C.cellInter E F hE hF, h.inf_eq_bot])
  have h₂ : C.ν (E ∪ F)ᶜ = 0 := measure_eq_zero_of_cell_eq_bot C (hE.union hF).compl (by
    have c := C.cell_isCompl (hE.union hF)
    rw [C.cellUnion E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.cell_mono_ae hF hE.compl ?_).antisymm (C.cell_mono_ae hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE

theorem exists_ereal_level_set_model (x : Filtration2 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E measurable_coe_real cell using hx
  refine ⟨fun ω => ⨅ q : ℚ, if ω ∈ E q then ⊤ else ((q : ℝ) : EReal),
    .iInf fun q => .ite (measurable_coe_real q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {q : ℚ // (q : ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← iInf_rat_step_below]
  simp only [← cell]
  rw [← cell_iInter2 C fun q : {q : ℚ // (q : ℝ) < a} => measurable_coe_real q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq : ω ∈ E q <;> simp [hq]

theorem exists_model_at_tower_stage (x : Filtration2 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, measurable_coe_real, cell⟩ := exists_ereal_level_set_model C x hx
  have hMeasLevel : ∀ a : ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const measurable_coe_real
  have high : C.ν (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ g ω}) = 0 :=
    measure_eq_zero_of_cell_eq_bot C (.iInter fun n => hMeasLevel n) (by
      simp only [C.cell_iInter fun n : ℕ => hMeasLevel n, cell, iInf_nat_step_eq_bot])
  have low : C.ν (⋃ n : ℕ, {ω | ((-n : ℝ) : EReal) ≤ g ω})ᶜ = 0 :=
    measure_eq_zero_of_cell_eq_bot C (MeasurableSet.iUnion fun n : ℕ => hMeasLevel (-n)).compl (by
      have c := C.cell_isCompl (MeasurableSet.iUnion fun n : ℕ => hMeasLevel (-n))
      simp only [C.cell_iUnion fun n : ℕ => hMeasLevel (-n), cell, iSup_neg_nat_step_eq_top] at c
      exact eq_bot_of_top_isCompl c)
  have real : ∀ᵐ ω ∂C.ν, ((g ω).toReal : EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, measurable_coe_real.ereal_toReal, fun a => ?_⟩
  have hMeasToRealLe : MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const measurable_coe_real.ereal_toReal
  rw [← cell]
  refine (C.cell_mono_ae hMeasToRealLe (hMeasLevel a) ?_).antisymm (C.cell_mono_ae (hMeasLevel a) hMeasToRealLe ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)

theorem cell_neg_level_set_of_opposite {x x' : Filtration2 L} (h : Filtration2.IsOpposite x x') (hx' : ∀ a,
    ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (measurable_coe_real : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hMeasLevel : ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const measurable_coe_real
  have compl := (h.symm.isCompl_step_iSup_gt a).symm
  rw [← iSup_step_of_tendsto_above x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.cell_iUnion hMeasLevel] at compl
  rw [← e, cell_eq_compl_of_isCompl C (.iUnion hMeasLevel) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells

theorem exists_cellDecomposition {J : Type} {x x' : J → Filtration2 L} (h : Filtration2.CompatibleOppositePairs x x') :
    ∃ C : MeasureLattice (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, Filtration2.IsCellSplit (x j) (x' j) S) → C.IsCellSplit S := by
  have hCellSpec := fun j => (h.of_equiv2 j).compatible_elements_closed
  let K : Sublattice L :=
    { carrier := {S | ∀ j, Filtration2.IsCellSplit (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (hCellSpec j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (hCellSpec j).2.2.2.1 (hS j) (hT j) }
  have closed : ValuedLattice.valClosure (K : Set L) ⊆ K := fun S hS j =>
    (hCellSpec j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem : ∀ j a, (x j).step a ∈ K := fun j a i => (h.eval_pairing_cancels i j).1 a
  have mem' : ∀ j a, (x' j).step a ∈ K := fun j a i => (h.eval_pairing_cancels i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := exists_cell_decomposition (K := K) (fun j => (hCellSpec j).1) (fun j => (hCellSpec j).2.1) closed
  have step := fun j a => cells _ (step_mem_center_of_opposite closed (h.of_equiv2 j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have hCellMem := fun j a =>
    cells _ (step_mem_center_of_opposite closed (h.of_equiv2 j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f measurable_coe_real cell using fun j => exists_model_at_tower_stage C (x j) (step j)
  exact ⟨C.comap2 (fun ω j => f j ω) (Measurable.of_eval measurable_coe_real),
    fun j a => ⟨cell j a, cell_neg_level_set_of_opposite C (h.of_equiv2 j) (hCellMem j) (measurable_coe_real j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval measurable_coe_real hE)⟩

end AuxiliaryTheory.MeasureLatticeRepresentation
