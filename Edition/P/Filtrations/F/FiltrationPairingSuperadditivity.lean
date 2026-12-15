/- Reading edition
Defines the filtration pairing by integrating coordinate products and derives
superadditivity for finite-range summands from the supermodularity of indicator pairings.
-/

module

public import P.Filtrations.J.JointMeasureUnderReparametrization
public import P.Filtrations.F.FiniteFiltrationDegreeSuperadditivity
public import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {L : Type*} [CompleteValuedLattice L]

def pairing5 (x y : Filtration2 L) : ℝ := ∫ p, p.1 * p.2 ∂jointMeasure x y

private theorem integrable_fst (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable one_le_two

private theorem integrable_mul3 (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable_mul (memLp_snd_jointMeasure x y)

theorem pairing_indicator_iSup_upper (z x : Filtration2 L) {U : Set ℝ} (hU : IsUpperSet U) :
    pairing5 z (indicator2 (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂jointMeasure z x := by
  have law := jointMeasure_comp _ _ admissible_id (admissible_indicator_upper_set hU) z x
  rw [comp_id2] at law
  have measurable_coe_real : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((admissible_indicator_upper_set hU).mono.measurable.comp measurable_snd)
  rw [pairing5, bool_indicator_eq_comp_upper x hU, law, integral_map measurable_coe_real.aemeasurable (by fun_prop)]
  rfl

theorem pairing_indicator_step (z x : Filtration2 L) (a : ℝ) :
    pairing5 z (indicator2 (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂jointMeasure z x := by
  rw [← iSup_step_Ici, pairing_indicator_iSup_upper z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem pairing_indicator_top (z x : Filtration2 L) : pairing5 z (indicator2 ⊤) = ∫ p, p.1 ∂jointMeasure z x := by
  simpa [x.top] using pairing_indicator_iSup_upper z x isUpperSet_univ

theorem pairing_eq_integrated_degree (z x : Filtration2 L) : pairing5 z x = integratedDegree (fun S => pairing5 z (indicator2 S)) x := by
  simp only [integratedDegree, pairing_indicator_step, pairing_indicator_top z x]
  rw [integral_split_centered_at_zero (integrable_centered_inner_step measurable_snd measurable_fst (integrable_fst z x)
      (integrable_mul3 z x)),
    integral_centered_inner_step measurable_snd measurable_fst (integrable_fst z x) (integrable_mul3 z x), pairing5]

private theorem centered_indicator_integral_eq_val (z : Filtration2 L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂jointMeasure z (indicator2 S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂jointMeasure z (indicator2 S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (indicator2 S).step 1 = S := step_indicator_of_pos_le_one S one_pos le_rfl
  congr 1
  · rw [← one, ← jointMeasure_Ici_prod_Ici, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← jointMeasure_univ_prod_Ici z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem pairing_indicator_integral_formula (z : Filtration2 L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      pairing5 z (indicator2 S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have measurable_coe_real : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (jointMeasure z (indicator2 S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have hIntegrable : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (jointMeasure z (indicator2 S)) :=
    ((integrable_fst z (indicator2 S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← centered_indicator_integral_eq_val]
  refine ⟨integrable_centered_inner_step measurable_fst measurable_coe_real int hIntegrable, ?_⟩
  rw [integral_centered_inner_step measurable_fst measurable_coe_real int hIntegrable]
  simpa only [step_indicator_of_pos_le_one S one_pos le_rfl, mul_comm] using pairing_indicator_step z (indicator2 S) 1

theorem pairing_indicator_bot (z : Filtration2 L) : pairing5 z (indicator2 ⊥) = 0 := by
  simp [(pairing_indicator_integral_formula z ⊥).2, CompleteValuedLattice.val_bot]

theorem pairing_indicator_supermodular (z : Filtration2 L) (S T : L) :
    pairing5 z (indicator2 S) + pairing5 z (indicator2 T) ≤ pairing5 z (indicator2 (S ⊔ T)) + pairing5 z (indicator2 (S ⊓ T)) := by
  simp only [(pairing_indicator_integral_formula z _).2]
  rw [← integral_add (pairing_indicator_integral_formula z _).1 (pairing_indicator_integral_formula z _).1,
    ← integral_add (pairing_indicator_integral_formula z _).1 (pairing_indicator_integral_formula z _).1]
  refine integral_mono ((pairing_indicator_integral_formula z _).1.add (pairing_indicator_integral_formula z _).1)
    ((pairing_indicator_integral_formula z _).1.add (pairing_indicator_integral_formula z _).1) fun a => ?_
  have h₁ := ValuedLattice.val_inf_add_le_val_inf_sup (z.step a) S T
  have h₂ := ValuedLattice.val_sup_add_val_inf2 S T
  dsimp only
  split_ifs <;> linarith

theorem pairing_add_le_pairing_sum (z : Filtration2 L) {x y : Filtration2 L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    pairing5 z x + pairing5 z y ≤ pairing5 z (sum2 x y) := by
  rw [pairing_eq_integrated_degree z x, pairing_eq_integrated_degree z y, pairing_eq_integrated_degree z (sum2 x y)]
  exact integratedDegree_add_le_sum _ ⊤ (pairing_indicator_bot z) (fun S _ T _ =>
      pairing_indicator_supermodular z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end AuxiliaryTheory.Filtration2.Pairing2
