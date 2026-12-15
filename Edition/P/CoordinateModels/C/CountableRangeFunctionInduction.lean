/- Reading edition
Extends predicates from generating indicators to countably valued functions using
algebraic closure properties and eventual pointwise equality. Also proves rank convergence
for the corresponding functional calculus.
-/

module

public import P.CoordinateModels.F.FunctionalCalculusForGradings

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.MeasurableFunctionalCalculus
variable {K : Type} [Field K] {X : Type} [measurableSpace2 : MeasurableSpace X]

structure Closed2 (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, CountablyValued f → CountablyValued g → P f → P g → P (f + g)
  mul : ∀ f g, CountablyValued f → CountablyValued g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, CountablyValued f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), CountablyValued f → (∀ n, CountablyValued (g n)) → (∀ n, P (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace Closed2
variable {P : (X → K) → Prop} (h : Closed2 P) {E F : Set X}
include h

theorem topPath : P 0 := by simpa using h.smul 0 1 (CountablyValued.const 1) h.one

theorem indicator_compl2 (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have simp := CountablyValued.indicator3 (K := K) hE
  have := h.add _ _ (CountablyValued.const 1) (simp.map ((-1 : K) • ·)) h.one (h.smul (-1) _ simp pE)
  rwa [Set.indicator_compl, sub_eq_add_neg, ← neg_one_smul K]

theorem inter2 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (pF : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.indicator3 hE) (.indicator3 hF) pE pF

theorem union2 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (pF : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  rw [← compl_compl (E ∪ F), Set.compl_union]
  exact h.indicator_compl2 (hE.compl.inter hF.compl) (h.inter2 hE.compl hF.compl (h.indicator_compl2 hE pE) (h.indicator_compl2 hF pF))

theorem indicator_iUnion {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have measurable_coe_real : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  refine h.lim _ (fun n => (Set.accumulate E n).indicator 1) (.indicator3 (.iUnion hE)) (fun n => .indicator3 (measurable_coe_real n))
    (fun n => ?_) fun x => ?_
  · induction n with
    | zero => simpa using pE 0
    | succ n ih => rw [Set.accumulate_succ]; exact h.union2 (measurable_coe_real n) (hE _) ih (pE _)
  · by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_accumulate.2 ⟨k, hn, hk⟩)]
    · refine .of_forall fun n => ?_
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hn => hx (Set.accumulate_subset_iUnion n hn)]

theorem indicator3 {𝒢 : Set (Set X)} (gen : measurableSpace2 = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) := by
  have measurable_coe_real : ∀ {E}, MeasurableSet[.generateFrom 𝒢] E → MeasurableSet E := fun hE => gen.ge _ hE
  replace hE : MeasurableSet[.generateFrom 𝒢] E := gen.le _ hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ => exact basic E hE
  | empty => simpa [Pi.zero_def] using h.topPath
  | compl E hE ih => exact h.indicator_compl2 (measurable_coe_real hE) ih
  | iUnion E hE ih => exact h.indicator_iUnion (fun n => measurable_coe_real (hE n)) ih

theorem finite_pairs (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : CountablyValued f) (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using h.topPath
  | insert c s hc ih =>
    have simp := CountablyValued.indicator3 (K := K) (hf.measurable_coe_real c)
    convert h.add _ _ (simp.map (c • ·)) (hf.map _) (h.smul c _ simp (ind _ (hf.measurable_coe_real c))) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : measurableSpace2 = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1)) {f : X → K}
    (hf : CountablyValued f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.left_independent_input_proof.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => (((Finset.range n).image c : Finset K) : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.finite_pairs (fun _ => h.indicator3 gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ ⟨x, rfl⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem (by simpa using ⟨k, hn, hk⟩) _
end Closed2

theorem Closed2.all_of_dense_Ici {P : (ℝ → K) → Prop} (h : Closed2 P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : CountablyValued f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.inter2 measurableSet_Ici measurableSet_Ici.compl (basic a ha) (h.indicator_compl2 measurableSet_Ici (basic b hb))

theorem rank_sub_tendsto_of_eventually_eq {M : FiniteRankModel.{0} K} (C : MeasureLattice X (M.Sub Unit)) {f : X →
    K} {g : ℕ → X → K} (hf : CountablyValued f)
    (hg : ∀ n, CountablyValued (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => FiniteRankModel.growthRate (funCalc C (g n) - funCalc C f)) atTop (𝓝 0) := by
  have := C.fin
  have measurable_coe_real : ∀ n, MeasurableSet {x | g n x ≠ f x} := fun n => by
    simpa [Set.preimage] using ((hg n).map₂ hf (· ≠ ·)).measurable_coe_real True
  have zero := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν measurable_coe_real
    fun x => (lim x).mono fun n hn => by simp [hn]
  rw [measure_empty] at zero
  simp only [growthRate_funCalc_sub (hg _) hf]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp zero

end AuxiliaryTheory.CoordinateModels.MeasurableFunctionalCalculus
