/- Reading edition
Constructs joins and meets of stage representatives, proves their realization formulas
under suitable lower bounds, and establishes monotonicity of shifts and modular actions.
-/

module

public import P.Auxiliary.E.EventualLinearDominationOrder

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale}

theorem eventually_sum_card_cube_le (l l' : StageRepresentative A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith

theorem eventually_fromCols_entries_bounded (l l' : StageRepresentative A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    entriesBoundedBy (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.eventually_pos_scale] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)

theorem eventually_zero_left_entries_bounded (l l' : StageRepresentative A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    entriesBoundedBy (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i

def append2 (l l' : StageRepresentative A σ) : StageRepresentative A σ :=
  of_dist_le2 (fun J => blockSum2 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => generated_direct_sum (l.word J) (l'.word J)) (eventually_sum_card_cube_le l l') (eventually_fromCols_entries_bounded l l')

def meetKernel (l l' : StageRepresentative A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  blockSum2 (l.S J) (l'.S J) ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem mem_meetKernel_iff {l l' : StageRepresentative A σ} {J : ℕ} {x} : x ∈ (meetKernel l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      AuxiliaryTheory.act2 A.M.W (l.t J) (x ∘ .inl) + AuxiliaryTheory.act2 A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [meetKernel, SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2, arithmeticAction_fromCols]
  rfl

theorem generated_meetKernel (l l' : StageRepresentative A σ) (J : ℕ) : A.Generated (meetKernel l l' J) :=
  generated_inf (generated_direct_sum (l.word J) (l'.word J)) (generated_comap _ generated_bot)

def meet2 (l l' : StageRepresentative A σ) : StageRepresentative A σ :=
  of_dist_le2 (meetKernel l l') (fun J => Matrix.fromCols 0 (l'.t J)) (generated_meetKernel l l')
      (eventually_sum_card_cube_le l l') (eventually_zero_left_entries_bounded l l')

theorem le_join_left (l l' : StageRepresentative A σ) : l ≤ append2 l l' :=
  le_mk_iff.2 ⟨_, (boundedStructure_ofFun fun _ => id).fromRows2 boundedStructure_zero, .of_forall fun J x hx => by
    rw [arithmeticAction_fromRows, arithmeticAction_selection_apply, arithmeticAction_zero_apply, arithmeticAction_fromCols]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩

theorem le_join_right2 (l l' : StageRepresentative A σ) : l' ≤ append2 l l' :=
  le_mk_iff.2 ⟨_, boundedStructure_zero.fromRows2 (boundedStructure_ofFun fun _ => id), .of_forall fun J x hx => by
    rw [arithmeticAction_fromRows, arithmeticAction_selection_apply, arithmeticAction_zero_apply, arithmeticAction_fromCols]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩

theorem meet_le_left (l l' : StageRepresentative A σ) : meet2 l l' ≤ l :=
  mk_le_iff.2 ⟨_, (boundedStructure_ofFun fun _ => .inl).neg2, .of_forall fun J x hx => by
    rw [arithmeticAction_neg_apply, arithmeticAction_selection_apply, arithmeticAction_fromCols,
        arithmeticAction_zero_apply, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (mem_meetKernel_iff.1 hx).1.1, eq_neg_of_add_eq_zero_right (mem_meetKernel_iff.1 hx).2⟩⟩

theorem meet_le_right (l l' : StageRepresentative A σ) : meet2 l l' ≤ l' :=
  mk_le_iff.2 ⟨_, boundedStructure_ofFun fun _ => .inr, .of_forall fun J x hx => by
    rw [arithmeticAction_selection_apply, arithmeticAction_fromCols, arithmeticAction_zero_apply, zero_add]
    exact ⟨(mem_meetKernel_iff.1 hx).1.2, rfl⟩⟩

theorem BoundedBelowByShift.mono {l l' : StageRepresentative A σ} (h : l.BoundedBelowByShift) (le : l ≤ l') : l'.BoundedBelowByShift :=
  h.imp fun _ hφ => hφ.trans le

theorem unit_boundedBelowByShift : (o : StageRepresentative A σ).BoundedBelowByShift := ⟨0, by rw [neg_zero]; exact shift_zero_le o⟩

theorem shift_mono2 (l : StageRepresentative A σ) {ϑ outerShift : ℝ} (h : ϑ ≤ outerShift) : shift2 ϑ l ≤ shift2 outerShift l :=
  (le_shift_of_nonneg (outerShift - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (shift_shift_equiv_shift_add ϑ (outerShift - ϑ) l).1)

theorem BoundedBelowByShift.meet2 {l l' : StageRepresentative A σ} (h : l.BoundedBelowByShift) (h' :
    l'.BoundedBelowByShift) : (meet2 l l').BoundedBelowByShift := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := const_le_iff.1 ((shift_mono2 o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := const_le_iff.1 ((shift_mono2 o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', const_le_mk_iff.2 ⟨_, hg.neg2.fromRows2 hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [arithmeticAction_fromRows, arithmeticAction_neg_apply, mem_meetKernel_iff, arithmeticAction_fromCols,
      arithmeticAction_zero_apply, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩

theorem rationalVolume_meetKernel (d : DegreeTheory A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.rationalVolume S t + d.rationalVolume S' t' - d.rationalVolume (blockSum2 S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have hProjRight : ∀ x, AuxiliaryTheory.act2 A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_one_apply, zero_add]
  have wK : A.Generated K := generated_inf (generated_direct_sum hS hS') (generated_comap _ generated_bot)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have hMapPrEq : (K.map pr : A.M.Sub ι') = S' := by
    refine SubmoduleModel.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, hProjRight]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -AuxiliaryTheory.act2 A.M.W t' y ∈ (S.map t).1 := ht ▸ SubmoduleModel.Sub.mem_top2 _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, SubmoduleModel.Sub.mem_comap2.2 (SubmoduleModel.Sub.mem_bot2.2 ?_)⟩, hProjRight _⟩
      rw [arithmeticAction_fromCols]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ SubmoduleModel.Sub.comap2 (t' * pr) ⊥ = blockSum2 (S ⊓ SubmoduleModel.Sub.comap2 t ⊥) (S' ⊓
      SubmoduleModel.Sub.comap2 t' ⊥) := by
    refine SubmoduleModel.Sub.ext fun x => ?_
    simp only [hK, SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_comap2,
        SubmoduleModel.Sub.mem_bot2, arithmeticAction_fromCols, arithmeticAction_mul_apply, hProjRight]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.Generated X → A.Generated X' → d.rationalVolume (blockSum2 X X') pr = 0 := by
    intro X X' hX hX'
    have := d.rationalVolume_fromCols_of_map_le hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.rationalVolume_eq_zero_of_map_bot hX (by simp),
        d.rationalVolume_eq_zero_of_map_bot (generated_direct_sum hX hX') (by simp),
      SubmoduleModel.Sub.comap_zero2, inf_top_eq] at this
    linarith
  have h₁ := d.rationalVolume_fromCols_of_map_le hS hS' t t' (ht ▸ le_top)
  have h₂ := d.rationalVolume_mul_add_kernel wK t' pr
  rw [ker, zero (generated_inf hS (generated_comap _ generated_bot)) (generated_inf hS' (generated_comap _ generated_bot)),
      hMapPrEq, mul] at h₂
  linarith

variable {d : DegreeTheory A} (R : (rankStructure d σ).Real)

theorem realize_join (l l' : StageRepresentative A σ) : R.U (append2 l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (append2 l l') := sup_le (R.mono (le_join_left l l')) (R.mono (le_join_right2 l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (Closed2.le_of_le_joinShiftedUnit (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.joinShiftedUnit φ (R.U (append2 l l'))) ?_)
  have volume3 : _ = R.C.toMeasuredLattice.volume3 (R.C.joinShiftedUnit φ (R.U (append2 l l'))) :=
    tendsto_nhds_unique (tendsto_height_sup R φ l l') (tendsto_height_mk R φ)
  exact congrArg Subtype.val (ValuedLattice.eq_of_le_of_val_le (L := R.C.L Unit)
    (a := ⟨_, R.C.supShiftedOriginMem φ _ mem⟩) (b := ⟨_, R.C.supShiftedOriginMem φ _ (R.mem _)⟩) (sup_le_sup_right le _) volume3.ge)

theorem realize_meet {l l' : StageRepresentative A σ} (h : l.BoundedBelowByShift) (h' : l'.BoundedBelowByShift) :
    R.U (meet2 l l') = R.U l ⊓ R.U l' := by
  have le : R.U (meet2 l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (meet_le_left l l')) (R.mono (meet_le_right l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, hUpper10⟩ := (h.mono (le_join_left l l')).U R
  obtain ⟨hLower5, -, hVolumeLim⟩ := (h.meet2 h').U R
  have volume3 := tendsto_nhds_unique hVolumeLim (((lim.add lim').sub hUpper10).congr' ?_)
  · have hUnitPair := MeasuredLattice.volume_sup_add_inf (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [realize_join] at volume3
    refine congrArg Subtype.val (ValuedLattice.eq_of_le_of_val_le (L := R.C.L Unit)
      (a := ⟨_, hLower5⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' hUnitPair).le.trans volume3.ge
  · filter_upwards [h.eventually_map_eq_top] with J hIndexJ
    rw [meet2, append2, height_mk, height_mk, meetKernel, rationalVolume_meetKernel d (l.word J) (l'.word J) _ hIndexJ, sub_div, add_div]

theorem modularAction_mono (g : ℕ → finiteRenamingGroup CoordSlot) {l l' : StageRepresentative A σ} (h :
    l ≤ l') : modularAction g l ≤ modularAction g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J hIndexJ => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).mapComm _ _).ge.trans ((A.act.hom (g J)).mono hIndexJ.1)
  · refine ((A.act.hom (g J)).mono hIndexJ.2).trans_eq ?_
    rw [SubmoduleModel.Hom.comapComm, SubmoduleModel.Hom.app_bot]
    rfl

theorem modularAction_one (g : ℕ → finiteRenamingGroup CoordSlot) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) :
    (modularAction g (sub2 S h) : StageRepresentative A σ) = sub2 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J =>
        generated_action _ (h J) := by
  simp only [modularAction, sub2, of_dist_le2]
  congr
  exact funext fun J => (A.act.hom (g J)).mapComm _ _

theorem modularAction_unit (g : ℕ → finiteRenamingGroup CoordSlot) : (modularAction g o : StageRepresentative A σ) = o := by
  rw [o, modularAction_one]
  simp only [SubmoduleModel.Hom.app_top]

end StageRepresentative
end AuxiliaryTheory
