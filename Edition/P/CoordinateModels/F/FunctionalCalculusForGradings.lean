/- Reading edition
Constructs a functional calculus sending countably valued measurable functions to
commuting endomorphisms via a lattice valued measure, proves algebraic and stabilization
properties, and builds graded torus actions and L² gradings.
-/

module

public import P.CoordinateModels.S.ShiftedFiltrationApproximation
public import P.Auxiliary.O.OppositeFiltrationsInCommonLpSpaces
import P.CoordinateModels.M.MeasureLatticeCellsAndStability
import P.Auxiliary.F.FiltrationIntegrabilityCriteria
import P.Auxiliary.O.OppositeFiltrationsAndStepDistances

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] {M M' : FiniteRankModel.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure CountablyValued {β : Type} (f : X → β) : Prop where
  measurable_coe_real : ∀ k, MeasurableSet (f ⁻¹' {k})
  left_independent_input_proof : (Set.range f).Countable
namespace CountablyValued
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem measurable_set_preimage (hf : CountablyValued f) (T : Set β) : MeasurableSet (f ⁻¹' T) :=
  MeasureLatticeStability.measurableSet_preimage_of_fibers hf.measurable_coe_real hf.left_independent_input_proof T
theorem const (k : β) : CountablyValued fun _ : X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j} : Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : CountablyValued f) {h : Y → X} (hh : Measurable h) : CountablyValued (f ∘ h) :=
  ⟨fun k => hh (hf.measurable_coe_real k), hf.left_independent_input_proof.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : CountablyValued f) (φ : β → γ) : CountablyValued fun x => φ (f x) :=
  ⟨fun k => hf.measurable_set_preimage (φ ⁻¹' {k}), (hf.left_independent_input_proof.image φ).mono (Set.range_comp φ f).le⟩
private theorem pair2 (hf : CountablyValued f) (hg : CountablyValued g) : CountablyValued fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.measurable_coe_real k.1).inter (hg.measurable_coe_real k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.left_independent_input_proof.prod hg.left_independent_input_proof).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
theorem map₂ (hf : CountablyValued f) (hg : CountablyValued g) (φ : β → γ → δ) : CountablyValued fun x => φ (f x) (g x) :=
  (hf.pair2 hg).map fun k => φ k.1 k.2
theorem of_measurable_int {h : X → ℤ} (hh : Measurable h) : CountablyValued h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem indicator3 {E : Set X} (hE : MeasurableSet E) : CountablyValued (E.indicator (1 : X → K)) := by
  classical
  have prop : CountablyValued fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1 : K) else 0
end CountablyValued

section Cell
variable (C : MeasureLattice X (M.Sub Unit))
private theorem exists_operator_of_countably_valued {e : Set X → Compatibility M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → endoRange (e E) = C.cell E) {f : X → K} (hf : CountablyValued f) :
    ∃ u : Compatibility M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E := by
  obtain ⟨u, hu⟩ := FiniteRankModel.exists_rank_sum_of_summable (fun k => k • e (f ⁻¹' {k}))
    ((MeasureLatticeStability.summable_measureReal_fibers C.ν hf.measurable_coe_real).of_nonneg_of_le (fun _ =>
        FiniteRankModel.rank_nonneg _) fun k =>
      (FiniteRankModel.dim_mono ((SubmoduleModel.Sub.endoMap_smul_le k _ ⊤).trans (image _ (hf.measurable_coe_real k)).le)).trans
        (C.valCell _ (hf.measurable_coe_real k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (eq_zero_of_rank_bound_tendsto_zero hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty : e ∅ = 0 := endoRange_eq_bot_iff.1 ((image _ .empty).trans C.cell_empty)
  have sum : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.measurable_coe_real k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    rw [smul_mul_assoc, ← inter _ _ (hf.measurable_coe_real j) hE,
      Set.eq_empty_of_forall_notMem (s := _ ∩ E) fun x hx => hj (hx.1.symm.trans (h x hx.2)), empty,
      _root_.smul_zero]
  rw [← sum, ← sub_mul]
  exact (FiniteRankModel.rank_mul_le_both _ _).1
theorem exists_functional_calculus : ∃ F : (X → K) → Compatibility M, F 1 = 1 ∧
    (∀ f g, CountablyValued f → CountablyValued g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, CountablyValued f → F (a • f) = a • F f) ∧
    (∀ f, CountablyValued f → endoRange (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ CountablyValued f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := FiniteRankModel.exists_cell_projections C
  choose u hu using fun f (hf : CountablyValued f) => exists_operator_of_countably_valued C inter image hf
  let F : (X → K) → Compatibility M := fun f => if hf : CountablyValued f then u f hf else 0
  have spec : ∀ {f}, CountablyValued f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f * e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top : ∀ {β : Type} {q : X → β}, CountablyValued q → ⨆ k, endoRange (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.measurable_coe_real k)).trans (MeasureLatticeStability.iSup_cell_fibers_eq_top
        C hq.measurable_coe_real hq.left_independent_input_proof)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => MeasureLatticeStability.ext_mul_of_iSup_endoRange_eq_top
      (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have measurable_coe_real := (hf.pair2 hg).measurable_coe_real
    have fst := fun k => spec hf k.1 _ (measurable_coe_real k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (measurable_coe_real k) fun _ hx => congrArg Prod.snd hx
    refine ⟨MeasureLatticeStability.ext_mul_of_iSup_endoRange_eq_top (top (hf.pair2 hg)) fun k =>
        ?_, MeasureLatticeStability.ext_mul_of_iSup_endoRange_eq_top (top (hf.pair2 hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (measurable_coe_real k) fun _ hx => congrArg (fun k : K × K => k.1 * k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (measurable_coe_real k) fun _ hx => congrArg (fun k : K × K => k.1 + k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.measurable_coe_real k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.measurable_coe_real k) fun _ hx => congrArg (a * ·) hx
  · have cells := MeasureLatticeStability.cell_preimage_eq_iSup_fibers C hf.measurable_coe_real hf.left_independent_input_proof {0}ᶜ
    rw [endoRange, ← top hf, FiniteRankModel.endoMap_iSup]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← endoRange_mul, spec hf k _ (hf.measurable_coe_real k) fun _ hx => hx]
    by_cases hk : k = 0
    · simp [hk, endoRange_eq_bot_iff]
    · rw [MeasureLatticeStability.endoRange_smul_of_ne_zero hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk),
        endoRange, image _ (hf.measurable_coe_real k)]
def funCalc (f : X → K) : Compatibility M := (exists_functional_calculus C).choose f
variable {C} {f g : X → K}
theorem funCalc_one : funCalc C 1 = 1 := (exists_functional_calculus C).choose_spec.1
theorem funCalc_mul (hf : CountablyValued f) (hg : CountablyValued g) : funCalc C (f * g) = funCalc C f * funCalc C g :=
  ((exists_functional_calculus C).choose_spec.2.1 f g hf hg).1
theorem funCalc_add (hf : CountablyValued f) (hg : CountablyValued g) : funCalc C (f + g) = funCalc C f + funCalc C g :=
  ((exists_functional_calculus C).choose_spec.2.1 f g hf hg).2
theorem funCalc_smul (a : K) (hf : CountablyValued f) : funCalc C (a • f) = a • funCalc C f :=
    (exists_functional_calculus C).choose_spec.2.2.1 a f hf
theorem endoRange_funCalc (hf : CountablyValued f) : endoRange (funCalc C f) = C.cell {x | f x ≠ 0} :=
    (exists_functional_calculus C).choose_spec.2.2.2.1 f hf
private theorem funCalc_of_not_countablyValued (hf : ¬ CountablyValued f) : funCalc C f = 0 :=
    (exists_functional_calculus C).choose_spec.2.2.2.2 f hf
theorem growthRate_funCalc_sub (hf : CountablyValued f) (hg : CountablyValued g) : FiniteRankModel.growthRate
    (funCalc C f - funCalc C g) = C.ν.real {x | f x ≠ g x} := by
  have simp : CountablyValued (f - g) := hf.map₂ hg (· - ·)
  have sub : funCalc C f - funCalc C g = funCalc C (f - g) := by rw [sub_eq_iff_eq_add, ← funCalc_add simp hg, sub_add_cancel]
  rw [sub, ← dim_endoRange, endoRange_funCalc simp, ← FiniteRankModel.val_eq_dim, C.valCell {x | (f - g) x ≠
      0} (simp.measurable_set_preimage {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)

section MeasurableSets
variable {E E' : Set X}
private theorem funCalc_indicator_mul (hE : MeasurableSet E) (hRenamed : MeasurableSet E') :
    funCalc C (E.indicator (1 : X → K)) * funCalc C (E'.indicator 1) = funCalc C ((E ∩ E').indicator 1) := by
  rw [← funCalc_mul (.indicator3 hE) (.indicator3 hRenamed), Set.inter_indicator_one]
private theorem funCalc_indicator_idem (hE : MeasurableSet E) :
    funCalc C (E.indicator (1 : X → K)) * funCalc C (E.indicator 1) = funCalc C (E.indicator 1) := by
  rw [funCalc_indicator_mul hE hE, Set.inter_self]
private theorem one_sub_funCalc_indicator (hE : MeasurableSet E) :
    1 - funCalc C (E.indicator (1 : X → K)) = funCalc C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← funCalc_add (.indicator3 hE.compl) (.indicator3 hE), Set.indicator_compl_add_self, funCalc_one]
private theorem endoRange_funCalc_indicator (hE : MeasurableSet E) : endoRange (funCalc C (E.indicator (1 : X → K))) = C.cell E := by
  rw [endoRange_funCalc (.indicator3 hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
private theorem funCalc_mul_indicator_of_const (hf : CountablyValued f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    funCalc C f * funCalc C (E.indicator 1) = k • funCalc C (E.indicator 1) := by
  rw [← funCalc_mul hf (.indicator3 hE), ← funCalc_smul k (.indicator3 hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem ext_of_mul_fibers {β : Type} {q : X → β} (hq : CountablyValued q) {u v : Compatibility M}
    (h : ∀ k, u * funCalc C ((q ⁻¹' {k}).indicator 1) = v * funCalc C ((q ⁻¹' {k}).indicator 1)) : u = v :=
  MeasureLatticeStability.ext_mul_of_iSup_endoRange_eq_top ((iSup_congr fun k => endoRange_funCalc_indicator
      (hq.measurable_coe_real k)).trans (MeasureLatticeStability.iSup_cell_fibers_eq_top C hq.measurable_coe_real
      hq.left_independent_input_proof)) h
end MeasurableSets

private theorem tendsto_fiber_sum (hf : CountablyValued f) : Tendsto (fun s : Finset K =>
    FiniteRankModel.growthRate (funCalc C f - ∑ k ∈ s, k • funCalc C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => FiniteRankModel.rank_nonneg _) (fun s =>
      ?_) (MeasureLatticeStability.tendsto_val_compl_cell_preimage C hf.measurable_coe_real
      hf.left_independent_input_proof)
  have measurable_coe_real := (hf.measurable_set_preimage (s : Set K)).compl
  have hFunCalcSubSum : funCalc C f - ∑ k ∈ s, k • funCalc C ((f ⁻¹' {k}).indicator 1) =
      funCalc C f * funCalc C ((f ⁻¹' (s : Set K))ᶜ.indicator 1) := ext_of_mul_fibers hf fun j => by
    have zero : funCalc C ((∅ : Set X).indicator (1 : X → K)) = 0 :=
        endoRange_eq_bot_iff.1 ((endoRange_funCalc_indicator .empty).trans C.cell_empty)
    have trace_zero_on_real_span : ∀ k ≠ j, k • funCalc C ((f ⁻¹' {k}).indicator 1) * funCalc C ((f ⁻¹'
        {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, funCalc_indicator_mul (hf.measurable_coe_real k) (hf.measurable_coe_real j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, _root_.smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, funCalc_indicator_mul measurable_coe_real (hf.measurable_coe_real j),
        ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => trace_zero_on_real_span k, smul_mul_assoc,
        funCalc_indicator_idem (hf.measurable_coe_real j),
        funCalc_mul_indicator_of_const hf (hf.measurable_coe_real j) fun _ hx => hx, sub_self,
            Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => trace_zero_on_real_span k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [hFunCalcSubSum, ← endoRange_funCalc_indicator (K := K) measurable_coe_real]
  exact (FiniteRankModel.rank_mul_le_both _ _).2
private theorem map_le_of_fibers (hf : CountablyValued f) {S T : M.Sub Unit}
    (h : ∀ k, S.mapEnd (funCalc C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.mapEnd (funCalc C f) ≤ T :=
  MeasureLatticeStability.endoMap_le_of_rank_tendsto (tendsto_fiber_sum hf) fun _ =>
    SubmoduleModel.Sub.endoMap_sum_le fun k _ => (SubmoduleModel.Sub.endoMap_smul_le k _ S).trans (h k)
private theorem cellSplit_iff_stab_indicator {S : M.Sub Unit} :
    C.IsCellSplit S ↔ ∀ E, MeasurableSet E → Stab (funCalc C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← endoRange_funCalc_indicator (K := K) hE, ← endoRange_funCalc_indicator (K := K) hE.compl, ← one_sub_funCalc_indicator hE]
    exact (SubmoduleModel.mapEnd_le_iff_split (funCalc_indicator_idem hE) S).symm
theorem stab_funCalc {S : M.Sub Unit} (hS : C.IsCellSplit S) (f : X → K) : Stab (funCalc C f) S := by
  by_cases hf : CountablyValued f
  · exact map_le_of_fibers hf fun k => cellSplit_iff_stab_indicator.1 hS _ (hf.measurable_coe_real k)
  · exact funCalc_of_not_countablyValued (C := C) hf ▸ Stab.topPath S
theorem cellSplit_of_stab {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (funCalc C (E.indicator 1)) S) : C.IsCellSplit S :=
  cellSplit_iff_stab_indicator.2 h
private theorem commute_funCalc {φ : Compatibility M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (funCalc C f) φ := by
  by_cases hf : CountablyValued f
  · refine ext_of_mul_fibers (C := C) hf fun k => ?_
    have comm : Commute (funCalc C ((f ⁻¹' {k}).indicator 1)) φ := MeasureLatticeStability.commute_of_stab_compl_ranges
        (funCalc_indicator_idem (hf.measurable_coe_real k))
      (by rw [endoRange_funCalc_indicator (hf.measurable_coe_real k)]; exact h _ (hf.measurable_coe_real k))
      (by rw [one_sub_funCalc_indicator (hf.measurable_coe_real k), endoRange_funCalc_indicator
          (hf.measurable_coe_real k).compl]; exact h _ (hf.measurable_coe_real k).compl)
    have const := funCalc_mul_indicator_of_const (C := C) hf (hf.measurable_coe_real k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact funCalc_of_not_countablyValued (C := C) hf ▸ Commute.zero_left _
private theorem algHom_funCalc (ψ : Compatibility M →ₐ[K] Compatibility M') {C' : MeasureLattice Y (M'.Sub Unit)} {h : Y →
    X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → endoRange (ψ (funCalc C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf : CountablyValued f) :
    ψ (funCalc C f) = funCalc C' (f ∘ h) := by
  have idem : ∀ E, MeasurableSet E → ψ (funCalc C (E.indicator 1)) = funCalc C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    SubmoduleModel.projector_eq_of_ranges_eq (by rw [← map_mul, funCalc_indicator_idem hE])
        (funCalc_indicator_idem (hh hE)) ((cell E hE).trans (endoRange_funCalc_indicator (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, one_sub_funCalc_indicator hE, map_one, one_sub_funCalc_indicator (hh hE)]
        exact (cell _ hE.compl).trans (endoRange_funCalc_indicator (hh hE).compl).symm)
  refine ext_of_mul_fibers (C := C') (hf.comp hh) fun k => ?_
  rw [funCalc_mul_indicator_of_const (hf.comp hh) ((hf.comp hh).measurable_coe_real k) fun _ hx =>
      hx, Set.preimage_comp, ← idem _ (hf.measurable_coe_real k),
    ← map_mul, funCalc_mul_indicator_of_const hf (hf.measurable_coe_real k) fun _ hx => hx, _root_.map_smul]
private theorem funCalc_comp_eq {C' : MeasureLattice Y (M.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf : CountablyValued f) : funCalc C f = funCalc C' (f ∘ h) :=
  algHom_funCalc (AlgHom.id K _) hh (fun E hE => (endoRange_funCalc_indicator hE).trans (cell E hE)) hf
theorem isEigen_funCalc_of_generated {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (measurable_coe_real : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, IsEigen (funCalc C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : IsEigen (funCalc C f) x y c := by
  have le : MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le measurable_coe_real
  refine fun a => map_le_of_fibers ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩ : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine MeasureLatticeStability.endoMap_le_of_rank_tendsto (squeeze_zero (fun _ => FiniteRankModel.rank_nonneg _)
      (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [growthRate_funCalc_sub (.indicator3 (le _ (hf' k))) (.indicator3 (measurable_coe_real _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁ : x ∈ f ⁻¹' {k} <;> by_cases h₂ : x ∈ A n <;> simp_all [Set.mem_symmDiff]
end Cell

@[ext] structure GradingRep (M : FiniteRankModel.{0} K) where
  up : M.F
  down2 : M.F
  of_equiv2 : Filtration2.IsOpposite up down2

namespace GradingRep
variable (n m : GradingRep M)
def neg2 : GradingRep M := ⟨n.down2, n.up, n.of_equiv2.symm⟩
abbrev IsCellSplit (S : M.Sub Unit) : Prop := Filtration2.IsCellSplit n.up n.down2 S
abbrev CancelsOnSteps (x : M.F) : Prop := Filtration2.CancelsOnSteps n.up n.down2 x
theorem exists_cellDecomposition : ∃ C : MeasureLattice ℝ (M.Sub Unit), C.ν = n.up.extendedGroupLaw ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.down2.step a) ∧
    ∀ S, C.IsCellSplit S ↔ n.IsCellSplit S := by
  have comm : Filtration2.CompatibleOppositePairs (fun _ : Unit => n.up) fun _ => n.down2 :=
    ⟨fun _ => n.of_equiv2, fun _ _ => ⟨n.of_equiv2.compatible_left, n.of_equiv2.compatible_right⟩⟩
  obtain ⟨C₀, coord, eval_pairing_cancels⟩ := comm.exists_cellDecomposition
  let C := C₀.comap2 (fun q => q ()) (measurable_pi_apply ())
  have up : ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have down2 : ∀ a, C.cell (Set.Iic (-a)) = n.down2.step a := fun a =>
    (congrArg C₀.cell (Set.ext fun q => le_neg)).trans (coord () a).2
  refine ⟨C, (Filtration2.extendedGroupLaw_eq_of_tail _ fun a => ?_).symm, fun a => ⟨up a, down2 a⟩, fun S =>
      ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.valCell _ measurableSet_Ici]
  · refine (n.of_equiv2.isCellSplit_iff S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← down2, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact MeasureLatticeStability.cell_mono C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact eval_pairing_cancels S (fun _ => h) _ (measurable_pi_apply () hE)
def gradedFamily : MeasureLattice ℝ (M.Sub Unit) := n.exists_cellDecomposition.choose
private theorem gradedFamily_Ici (a : ℝ) : n.gradedFamily.cell (Set.Ici a) = n.up.step a :=
    (n.exists_cellDecomposition.choose_spec.2.1 a).1
private theorem gradedFamily_Iic_neg (a : ℝ) : n.gradedFamily.cell (Set.Iic (-a)) = n.down2.step a :=
  (n.exists_cellDecomposition.choose_spec.2.1 a).2
private theorem gradedFamily_Iic (a : ℝ) : n.gradedFamily.cell (Set.Iic a) = n.down2.step (-a) := by rw [← gradedFamily_Iic_neg, neg_neg]
private theorem gradedFamily_cellSplit_iff {S : M.Sub Unit} : n.gradedFamily.IsCellSplit S ↔ n.IsCellSplit S :=
    n.exists_cellDecomposition.choose_spec.2.2 S
private theorem gradedFamily_cell_eq {C : MeasureLattice ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (down2 : ∀ a, C.cell (Set.Iic a) = n.down2.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) : n.gradedFamily.cell E = C.cell E :=
  MeasureLatticeStability.cell_eq_of_eq_closed_rays (fun a => (n.gradedFamily_Ici a).trans (up a).symm) (fun a =>
      (n.gradedFamily_Iic a).trans (down2 a).symm) hE
def subst_computed_inputs (f : ℝ → K) : Compatibility M := funCalc n.gradedFamily f
def commutesWithCalc (φ : Compatibility M) : Prop := ∀ f, Commute (n.subst_computed_inputs f) φ
def map {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (n : GradingRep M) : GradingRep M' :=
  ⟨mapFilt h n.up, mapFilt h n.down2, FiniteRankModel.isoTransfer_equiv _ _ n.of_equiv2⟩
theorem map_calc {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (f : ℝ → K) :
    liftEndo Φ (n.subst_computed_inputs f) = (n.map h).subst_computed_inputs f := by
  by_cases hf : CountablyValued f
  · refine algHom_funCalc (liftEndo Φ) measurable_id (fun E hE => ?_) hf
    rw [endoRange, ← Φ.app_top, ← app_endoMap, ← endoRange, endoRange_funCalc_indicator hE]
    exact ((n.map h).gradedFamily_cell_eq (C := n.gradedFamily.mapLattice (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.gradedFamily_Ici a)) (fun a => congrArg (Φ.app Unit) (n.gradedFamily_Iic a)) hE).symm
  · rw [subst_computed_inputs, subst_computed_inputs, funCalc_of_not_countablyValued hf, funCalc_of_not_countablyValued hf, map_zero]
theorem neg_calc (f : ℝ → K) : n.neg2.subst_computed_inputs f = n.subst_computed_inputs fun a => f (-a) := by
  by_cases hf : CountablyValued f
  · refine funCalc_comp_eq measurable_neg (fun E hE => n.neg2.gradedFamily_cell_eq (C := n.gradedFamily.comap2 _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.gradedFamily.cell (Set.ext fun b => le_neg)).trans (n.gradedFamily_Iic_neg a)
    · exact (congrArg n.gradedFamily.cell (Set.ext fun b => neg_le)).trans (n.gradedFamily_Ici (-a))
  · have hf' : ¬ CountablyValued fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [subst_computed_inputs, subst_computed_inputs, funCalc_of_not_countablyValued hf, funCalc_of_not_countablyValued hf']
theorem endoRange_calc_Ici (a : ℝ) : endoRange (n.subst_computed_inputs ((Set.Ici a).indicator 1)) = n.up.step a :=
  (endoRange_funCalc_indicator measurableSet_Ici).trans (n.gradedFamily_Ici a)
theorem endoRange_calc_Iic (a : ℝ) : endoRange (n.subst_computed_inputs ((Set.Iic (-a)).indicator 1)) = n.down2.step a :=
  (endoRange_funCalc_indicator measurableSet_Iic).trans (n.gradedFamily_Iic_neg a)
variable {n m}
theorem stab_diagonal {S : M.Sub Unit} (h : n.IsCellSplit S) (f : ℝ → K) : Stab (n.subst_computed_inputs f) S :=
  stab_funCalc (n.gradedFamily_cellSplit_iff.2 h) f
theorem commutesWithCalc_iff {φ : Compatibility M} : n.commutesWithCalc φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.down2.step a) :=
  ⟨fun h => ⟨fun a => n.endoRange_calc_Ici a ▸ MeasureLatticeStability.stab_endoRange_of_commute (h _),
      fun a => n.endoRange_calc_Iic a ▸ MeasureLatticeStability.stab_endoRange_of_commute (h _)⟩,
    fun h => commute_funCalc fun _ => MeasureLatticeStability.stab_cell_of_stab_closed_rays n.gradedFamily (fun a =>
        (n.gradedFamily_Ici a).symm ▸ h.1 a)
      fun a => (n.gradedFamily_Iic a).symm ▸ h.2 (-a)⟩
theorem commutesWithCalc_of_cancels (h : n.CancelsOnSteps m.up) (h' : n.CancelsOnSteps m.down2) (f : ℝ →
    K) : n.commutesWithCalc (m.subst_computed_inputs f) := by
  obtain ⟨up, down2⟩ := m.of_equiv2.compatible_pairs_swap n.of_equiv2 h h'
  exact commutesWithCalc_iff.2 ⟨fun a => stab_diagonal (up a) f, fun a => stab_diagonal (down2 a) f⟩
theorem commutesWithCalc.mul {φ ψ : Compatibility M} (h : n.commutesWithCalc φ) (h' : n.commutesWithCalc ψ) :
    n.commutesWithCalc (φ * ψ) := fun f => (h f).mul_right (h' f)
theorem commutesWithCalc.inv2 {u : (Compatibility M)ˣ} (h : n.commutesWithCalc u.1) : n.commutesWithCalc u⁻¹.1 :=
    fun f => (h f).units_inv_right
theorem commutesWithCalc.is_cell_split_map {φ : Compatibility M} (h : n.commutesWithCalc φ) {S : M.Sub Unit}
    (hS : n.IsCellSplit S) : n.IsCellSplit (S.mapEnd φ) := by
  refine n.gradedFamily_cellSplit_iff.1 (cellSplit_of_stab fun E _ => ?_)
  rw [Stab, ← SubmoduleModel.Sub.mapEnd_mul, ← subst_computed_inputs, (h _).eq, SubmoduleModel.Sub.mapEnd_mul]
  exact SubmoduleModel.Sub.map_end_mono φ (stab_diagonal hS _)
theorem commutesWithCalc.eval_pairing_cancels {u : (Compatibility M)ˣ} (h : n.commutesWithCalc u.1) {x :
    M.F} (hx : n.CancelsOnSteps x) : n.CancelsOnSteps (unitAction2 u • x) :=
  fun a => h.is_cell_split_map (hx a)
theorem _root_.AuxiliaryTheory.CoordinateModels.smul_eq_self_of_stab {u : (Compatibility M)ˣ} {x : M.F} (h : ∀ a,
    Stab u.1 (x.step a)) : unitAction2 u • x = x :=
  Filtration2.ext (funext fun a => FiniteRankModel.eq_of_le_of_dim_le (h a) (dim_endoMap_unit u _).ge)

variable (n)
def _root_.AuxiliaryTheory.CoordinateModels.scaledFloor (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem scaledFloor_countablyValued (p D : ℕ) : CountablyValued (scaledFloor p D) :=
    .of_measurable_int (measurable_id.mul_const _).floor
theorem calc_zpow_mul (p D : ℕ) (s t : Kˣ) : (n.subst_computed_inputs fun a => ((s * t : Kˣ) : K) ^ scaledFloor p D a) =
    (n.subst_computed_inputs fun a => (s : K) ^ scaledFloor p D a) * n.subst_computed_inputs fun a => (t : K) ^ scaledFloor p D a := by
  rw [subst_computed_inputs, subst_computed_inputs, subst_computed_inputs,
      ← funCalc_mul ((scaledFloor_countablyValued p D).map ((s : K) ^ ·)) ((scaledFloor_countablyValued p D).map
      ((t : K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
theorem calc_zpow_one (p D : ℕ) : (n.subst_computed_inputs fun a => ((1 : Kˣ) : K) ^ scaledFloor p D a) = 1 :=
  (congrArg n.subst_computed_inputs (funext fun _ => one_zpow _)).trans funCalc_one
def tor (p D : ℕ) : Kˣ →* (Compatibility M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.subst_computed_inputs fun a => (t : K) ^ scaledFloor p D a
    map_one' := n.calc_zpow_one p D
    map_mul' := n.calc_zpow_mul p D }
theorem tor_val (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.subst_computed_inputs fun a => (t : K) ^ scaledFloor p D a := rfl
def prob (p D : ℕ) (i : ℤ) : Compatibility M := n.subst_computed_inputs ({a | scaledFloor p D a = i}.indicator 1)
private theorem scaledFloor_preimage_Ici {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    scaledFloor p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, scaledFloor, Int.le_floor, div_le_iff₀ (by positivity)]
private theorem projection_range_eq_cell (p D : ℕ) (i : ℤ) : endoRange (n.prob p D i) = n.gradedFamily.cell (scaledFloor p D ⁻¹' {i}) :=
  endoRange_funCalc_indicator ((scaledFloor_countablyValued p D).measurable_coe_real i)
private theorem summable_sq_dim {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * FiniteRankModel.size2 (endoRange (n.prob p D i)) := by
  refine (n.up.summable_sq_val_diff (δ := ((p : ℝ) ^ D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell : scaledFloor p D ⁻¹' {i} = scaledFloor p D ⁻¹' Set.Ici i \ scaledFloor p D ⁻¹' Set.Ici (i + 1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have measurable_coe_real := (scaledFloor_countablyValued p D).measurable_set_preimage
  rw [projection_range_eq_cell, ← FiniteRankModel.val_eq_dim, n.gradedFamily.valCell _ (measurable_coe_real _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (measurable_coe_real _),
    ← n.gradedFamily.valCell _ (measurable_coe_real _), ← n.gradedFamily.valCell _ (measurable_coe_real _),
        scaledFloor_preimage_Ici hp, scaledFloor_preimage_Ici hp,
    gradedFamily_Ici, gradedFamily_Ici, div_eq_mul_inv, div_eq_mul_inv]
theorem exists_grading_of_opposite {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : IntegerGrading M, (∀ i, G.π i = n.prob p D i) ∧
    (∀ φ : ℤ → K, G.subst_computed_inputs φ = n.subst_computed_inputs fun a => φ (scaledFloor p D a)) ∧
        (∀ i : ℤ, G.upperTail i = n.up.step (i / (p : ℝ) ^ D)) ∧
    ∀ i : ℤ, G.lowerTail i = ⨆ b > -(i / (p : ℝ) ^ D), n.down2.step b := by
  have simp := scaledFloor_countablyValued p D
  have join : ∀ T : Set ℤ, ⨆ l ∈ T, endoRange (n.prob p D l) = n.gradedFamily.cell (scaledFloor p D ⁻¹' T) := fun T => by
    simp only [projection_range_eq_cell]
    exact (MeasureLatticeStability.cell_preimage_eq_iSup_fibers n.gradedFamily simp.measurable_coe_real
        simp.left_independent_input_proof T).symm
  let G : IntegerGrading M :=
    { π := n.prob p D
      idem i := funCalc_indicator_idem (simp.measurable_coe_real i)
      trace_zero_on_real_span i j hij := endoRange_eq_bot_iff.1 <| (congrArg endoRange (funCalc_indicator_mul
          (simp.measurable_coe_real i) (simp.measurable_coe_real j))).trans <| by
        rw [endoRange_funCalc_indicator ((simp.measurable_coe_real i).inter (simp.measurable_coe_real j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.gradedFamily.cell_empty]
      total := (iSup_congr (n.projection_range_eq_cell p D)).trans (MeasureLatticeStability.iSup_cell_fibers_eq_top
          n.gradedFamily simp.measurable_coe_real simp.left_independent_input_proof)
      sq := n.summable_sq_dim hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.ext_mul_proj fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.diagonal_mul_proj]
    exact (funCalc_mul_indicator_of_const (simp.map φ) (simp.measurable_coe_real i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [scaledFloor_preimage_Ici hp, gradedFamily_Ici])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, scaledFloor_preimage_Ici hp, Set.compl_Ici, MeasureLatticeStability.cell_Iio_eq_iSup_Iic_neg]
    simp only [gradedFamily_Iic_neg]
theorem map_tor {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (liftEndo Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := Units.ext (n.map_calc h _)
end GradingRep

structure IsL2Measurable (C : MeasureLattice X (M.Sub Unit)) (h : X → ℝ) : Prop where
  measurable_coe_real : Measurable h
  mem : MemLp h 2 C.ν
def ofL2Function {C : MeasureLattice X (M.Sub Unit)} {h : X → ℝ} (hh : IsL2Measurable C h) : GradingRep M :=
  ⟨C.level2 (hh.mem.toLp h), C.level2 (-hh.mem.toLp h), C.filtration_neg_pair _⟩
section
variable {C : MeasureLattice X (M.Sub Unit)} {h : X → ℝ} (hh : IsL2Measurable C h)
private theorem ofL2_up_step (a : ℝ) : (ofL2Function hh).up.step a = C.cell {x | a ≤ h x} :=
  C.filtration_step _ hh.measurable_coe_real hh.mem.coeFn_toLp a
private theorem ofL2_down_step (a : ℝ) : (ofL2Function hh).down2.step a = C.cell {x | a ≤ -h x} :=
  C.filtration_step _ hh.measurable_coe_real.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem ofL2_calc {f : ℝ → K} (hf : CountablyValued f) : (ofL2Function hh).subst_computed_inputs f = funCalc C (f ∘ h) :=
  funCalc_comp_eq hh.measurable_coe_real (fun _ => (ofL2Function hh).gradedFamily_cell_eq (C :=
      C.comap2 h hh.measurable_coe_real) (fun a => (ofL2_up_step hh a).symm)
    fun a => (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (ofL2_down_step hh (-a)).symm) hf
theorem ofL2_eq {n : GradingRep M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.down2.step a) : ofL2Function hh = n :=
  GradingRep.ext (Filtration2.ext (funext fun a => (ofL2_up_step hh a).trans (h₁ a)))
    (Filtration2.ext (funext fun a => (ofL2_down_step hh a).trans (h₂ a)))
end

end AuxiliaryTheory.CoordinateModels
