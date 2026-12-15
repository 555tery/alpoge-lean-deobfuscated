/- Reading edition
Represents measurable sets by lattice cells with matching measures, embeds L² functions
isometrically as filtrations, characterizes split elements, and constructs couplings
realizing joint laws.
-/

module

public import P.Auxiliary.O.OppositeFiltrationsAndMetricMaps
import P.Auxiliary.I.IsometricConeEmbeddingStructure
import P.Auxiliary.R.RealizingNestedMeasureTails
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.M.MomentTransferAndEvenMomentBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure MeasureLattice (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [CompleteValuedLattice L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  cellUniv : cell Set.univ = ⊤
  cellInter : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  cellUnion : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  valCell : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] MeasureLattice.fin
namespace MeasureLattice
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteValuedLattice L] (C : MeasureLattice Ω L)
open MetricCone Filtration2
theorem cell_empty : C.cell ∅ = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [C.valCell _ .empty]; simp)
theorem cell_mono_ae {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine ValuedLattice.le_of_rel_nonpos (sub_nonpos.2 ?_)
  rw [← C.cellInter E F hE hF, C.valCell E hE, C.valCell _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem cell_mono {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.cell_mono_ae hE hF h.eventuallyLE
private theorem cell_congr_ae {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.cell_mono_ae hE hF h.le).antisymm (C.cell_mono_ae hF hE h.symm.le)
private theorem mass_eq_measure_real_univ : mass2 L = C.ν.real Set.univ := by rw [mass2, ← C.cellUniv, C.valCell _ .univ]
private theorem cell_disjoint {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.cellInter E F hE hF, h.inter_eq, C.cell_empty]
theorem cell_isCompl {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.cell_disjoint hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.cellUnion _ _ hE hE.compl, Set.union_compl_self, C.cellUniv]⟩
theorem cell_iUnion {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have measurable_coe_real : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.cellUnion _ _ (measurable_coe_real n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (ValuedLattice.eq_of_le_of_val_le (iSup_le fun n => C.cell_mono (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.valCell _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.valCell _ (measurable_coe_real n)).ge.trans (ValuedLattice.val_mono (finite n))
theorem cell_iInter {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have measurable_coe_real : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.cellInter _ _ (measurable_coe_real n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine ValuedLattice.eq_of_le_of_val_le (le_iInf fun n => C.cell_mono (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.valCell _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (measurable_coe_real n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (ValuedLattice.val_mono (finite n)).trans (C.valCell _ (measurable_coe_real n)).le
private theorem levelSets_bounded {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IsFiltration fun a => C.cell {ω | a ≤ g ω} := by
  refine MeasureFiltrations.isFiltration_of_measure_tail (fun a b hab => C.cell_mono (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.valCell _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.mass_eq_measure_real_univ
theorem levelSets_lp (f : Lp ℝ 2 C.ν) :
    IsFiltration fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.levelSets_bounded (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
def level2 (f : Lp ℝ 2 C.ν) : Filtration2 L := Filtration2.of_dist_le2 (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.levelSets_lp f)
theorem filtration_step (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.level2 f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.cell_congr_ae ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact congrArg (a ≤ ·) (h₂.symm.trans h₁)
private theorem measurable_set_le {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
private theorem exists_measurable_rep (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
private theorem aemeasurable_pair (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
theorem joint_law (f g : Lp ℝ 2 C.ν) : jointMeasure (C.level2 f) (C.level2 g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, hFunctionEq⟩ := C.exists_measurable_rep f
  obtain ⟨g', hg, eg⟩ := C.exists_measurable_rep g
  rw [Measure.map_congr (hFunctionEq.prodMk eg)]
  refine jointMeasure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.filtration_step f hf hFunctionEq,
    C.filtration_step g hg eg, ← C.cellInter _ _ (measurable_set_le hf a) (measurable_set_le hg b), C.valCell _ ((measurable_set_le hf a).inter (measurable_set_le hg b))]
  rfl
theorem law_eq_map (f : Lp ℝ 2 C.ν) : (C.level2 f).extendedGroupLaw = C.ν.map f := by
  rw [extendedGroupLaw, joint_law, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.aemeasurable_pair f f)]
  rfl
theorem isometry_filtration : Isometry C.level2 := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq_integral_shiftOverlap, joint_law, integral_map (C.aemeasurable_pair f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
theorem filtration_zero : C.level2 0 = 0 := by
  ext a
  rw [C.filtration_step 0 measurable_zero (Lp.coeFn_zero ..), zero_step]
  split_ifs with h <;> simp [h, C.cellUniv, C.cell_empty]
private theorem filtration_linear_aux (f g : Lp ℝ 2 C.ν) : C.level2 (f + g) = C.level2 f ⊞₂ C.level2 g ∧
    pairing2 (C.level2 f) (C.level2 g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.level2 ((a : ℝ) • f) = a • C.level2 f :=
  isometry_cone_preserves_ops (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometry_filtration.dist_eq v w) C.filtration_zero trivial trivial
theorem filtration_add (f g : Lp ℝ 2 C.ν) : C.level2 (f + g) = C.level2 f ⊞₂ C.level2 g := (C.filtration_linear_aux f g).1
theorem filtration_smul (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.level2 ((c : ℝ) • f) = c • C.level2 f := (C.filtration_linear_aux f f).2.2 c
theorem inner_filtration (f g : Lp ℝ 2 C.ν) : pairing2 (C.level2 f) (C.level2 g) = inner ℝ f g := (C.filtration_linear_aux f g).2.1
theorem filtration_neg_pair (f : Lp ℝ 2 C.ν) : IsOpposite (C.level2 f) (C.level2 (-f)) := by
  rw [IsOpposite, ← filtration_add, add_neg_cancel, filtration_zero]
theorem filtration_relation (f g : Lp ℝ 2 C.ν) : CancelsOnSteps (C.level2 f) (C.level2 (-f)) (C.level2 g) :=
  ((C.filtration_neg_pair f).compatible_iff_inner_add_eq_zero _).2 (by rw [inner_filtration, inner_filtration, inner_neg_right, add_neg_cancel])
def IsCellSplit (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem cell_isCellSplit {E : Set Ω} (hE : MeasurableSet E) : C.IsCellSplit (C.cell E) := fun F hF => by
  rw [← C.cellInter E F hE hF, ← C.cellInter E _ hE hF.compl, ← C.cellUnion _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
private theorem eq_sup_iff_val_le (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  MeasureFiltrations.eq_sup_iff_val_le (C.cell_isCompl hE).disjoint S
private theorem val_inf_le_split {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.cellInter E F hE hF, C.cellInter E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.eq_sup_iff_val_le _ hF]
  exact MeasureFiltrations.split_inf_of_split (C.cell_isCompl hF).disjoint h (C.cell_isCellSplit hE F hF)
private theorem val_disjoint_add_le (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.cellUnion E F hE hF]
  exact MeasureFiltrations.val_inf_add_le_of_disjoint (C.cell_disjoint hE hF h) S
private theorem exists_restricted_measure {S : L} (h : C.IsCellSplit S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (ValuedLattice.val_mono inf_le_right).trans (C.valCell E hE).le
  obtain ⟨μ, _, hμ⟩ := exists_measure_of_dominated_additive C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => CompleteValuedLattice.val_nonneg _) le
    fun E F hE hF hEFRelation => by
      refine le_antisymm ?_ (C.val_disjoint_add_le S hE hF hEFRelation)
      have := C.val_inf_le_split (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left hEFRelation.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
private theorem inner_eq_integral {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    pairing2 (indicator2 S) (C.level2 f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.exists_measurable_rep f
  have law : (upper_companion ⊥ S (C.level2 f)).extendedGroupLaw = μ.map g := extendedGroupLaw_eq_of_tail _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, CompleteValuedLattice.val_Icc, coe_step_restrict, CompleteValuedLattice.val_bot, sub_zero, sup_bot_eq,
      C.filtration_step f hg e, inf_comm]
    exact hμ _ (measurable_set_le hg a)
  have mean := degree_restrict ⊥ S (C.level2 f)
  rw [indicator_bot, inner_zero_left2, sub_zero, Filtration2.mean2, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
theorem isCellSplit_iff (S : L) : C.IsCellSplit S ↔ ∀ f, Filtration2.IsCellSplit (C.level2 f) (C.level2 (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.exists_restricted_measure h
    rw [Filtration2.IsCellSplit, C.inner_eq_integral le hμ, C.inner_eq_integral le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have measurable_coe_real : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have hFunctionEq : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.level2 f).extendedGroupLaw {1 / 2} = 0 := by
      rw [law_eq_map, Measure.map_congr hFunctionEq, Measure.map_apply measurable_coe_real (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.filtration_neg_pair f).isCellSplit_iff S).1 (h f) _ atom
    rw [C.filtration_step f measurable_coe_real hFunctionEq, C.filtration_step (-f) measurable_coe_real.neg ((Lp.coeFn_neg f).trans hFunctionEq.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]
private theorem isCellSplit_add_step {z : Filtration2 L} (h : ∀ a, C.IsCellSplit (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.IsCellSplit ((z ⊞₂ C.level2 f).step a) :=
  (C.isCellSplit_iff _).2 fun k =>
    (C.filtration_neg_pair k).compatible_box (fun b => (C.isCellSplit_iff _).1 (h b) k) (C.filtration_relation k f) a
section JointlyUniformIndependent
variable {z : Filtration2 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (hUpperRectangle : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include hUpperRectangle hg eg
private theorem law_add : (z ⊞₂ C.level2 g).extendedGroupLaw = μ.map fun p => p.2 + g' p.1 := by
  have pair : jointMeasure z (C.level2 g) = μ.map fun p => (p.2, g' p.1) := jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.filtration_step g hg eg, inf_comm,
      ← hUpperRectangle _ _ (measurable_set_le hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [distribution_box, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
private theorem measure_le_val (h : ∀ a, C.IsCellSplit (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.level2 g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.level2 g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.exists_restricted_measure (C.isCellSplit_add_step h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have partialDiagonalSum := MeasureFiltrations.measure_add_tail_le_of_rectangles (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at partialDiagonalSum
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) partialDiagonalSum
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hUpperRectangle F _ hF).le.trans ?_)
    refine le_trans (ValuedLattice.val_mono (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := inf_step_le_box_step_add z (C.level2 g) (b - δ - s) s
    rw [sub_add_cancel, C.filtration_step g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.cell_mono hF (measurable_set_le hg s) hs))).trans add
  have lim := ((MeasureFiltrations.tendsto_measureReal_Ici_from_left (ρ := (z ⊞₂ C.level2 g).extendedGroupLaw) b).sub_const
    (val ((z ⊞₂ C.level2 g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.level2 g).step b))
  simp only [distribution_Ici, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, ValuedLattice.val_inf_sub_le_of_le (C.cell E) ((z ⊞₂ C.level2 g).anti (sub_le_self b pos.le))]
private theorem measure_eq_val (h : ∀ a, C.IsCellSplit (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.level2 g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.measure_le_val hUpperRectangle g hg eg h hE b
  have hComplStep := C.measure_le_val hUpperRectangle g hg eg h hE.compl b
  have parts := (MeasureFiltrations.val_inf_add_le_of_disjoint (C.cell_isCompl hE).disjoint ((z ⊞₂ C.level2 g).step b)).trans
    (ValuedLattice.val_mono inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← distribution_Ici, C.law_add hUpperRectangle g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl hComplStep))))
end JointlyUniformIndependent
theorem exists_coupling {z : Filtration2 L} (h : ∀ a, C.IsCellSplit (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.extendedGroupLaw ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, jointMeasure (C.level2 f) (z ⊞₂ C.level2 g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.exists_restricted_measure (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((ValuedLattice.val_mono (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := MeasureFiltrations.exists_joint_measure_of_tails le anti (ρ := z.extendedGroupLaw)
    (fun a => by rw [hm a _ .univ, C.cellUniv, inf_top_eq, distribution_Ici]) (by rw [distribution_univ, C.mass_eq_measure_real_univ])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have hUpperRectangle : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (extendedGroupLaw_eq_of_tail z fun a => ?_).symm, hUpperRectangle, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, hUpperRectangle _ _ .univ, C.cellUniv,
      top_inf_eq]
  obtain ⟨f', hf, hFunctionEq⟩ := C.exists_measurable_rep f
  obtain ⟨g', hg, eg⟩ := C.exists_measurable_rep g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact hFunctionEq.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine jointMeasure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.filtration_step f hf hFunctionEq]
  exact C.measure_eq_val hUpperRectangle g hg eg h (measurable_set_le hf a) b
theorem add_assoc_split {z : Filtration2 L} (h : ∀ a, C.IsCellSplit (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.level2 f ⊞₂ C.level2 g = z ⊞₂ C.level2 (f + g) ∧ ∀ a, C.IsCellSplit ((z ⊞₂ C.level2 f).step a) :=
  ⟨by rw [(C.filtration_neg_pair g).box_assoc_of_compatible (fun a => (C.isCellSplit_iff _).1 (h a) g) (C.filtration_relation g f), filtration_add],
    C.isCellSplit_add_step h f⟩
def mapLattice {L' : Type*} [CompleteValuedLattice L'] (φ : BoundedLatticeHom L L') (hWitness : ∀ a, val (φ a) = val a) : MeasureLattice Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  cellUniv := by rw [C.cellUniv]; exact φ.map_top'
  cellInter E F hE hF := by rw [C.cellInter E F hE hF]; exact φ.map_inf' _ _
  cellUnion E F hE hF := by rw [C.cellUnion E F hE hF]; exact φ.map_sup' _ _
  valCell E hE := by rw [hWitness, C.valCell E hE]
def comap2 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : MeasureLattice Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  cellUniv := C.cellUniv
  cellInter E F hE hF := C.cellInter _ _ (hπ hE) (hπ hF)
  cellUnion E F hE hF := C.cellUnion _ _ (hπ hE) (hπ hF)
  valCell E hE := by rw [C.valCell _ (hπ hE), map_measureReal_apply hπ hE]
end MeasureLattice

end AuxiliaryTheory
