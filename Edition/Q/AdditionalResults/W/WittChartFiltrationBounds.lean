/- Reading edition
Combines support and weighted filtration estimates to control polynomial evaluation under
Witt matrix actions and chart substitutions.
-/

module
public import Q.AdditionalResults.E.EvaluationNaturality
public import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace WittChartBounds
def truncatedSupportFiltration (k : Type*) [Field k] (n m : ℕ) : Filtration2 (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem mem_truncatedSupportFiltration_iff {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (truncatedSupportFiltration k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl

theorem truncatedSupportFiltration_mono (m : ℕ) : Monotone (truncatedSupportFiltration k n m).F := fun _ _ _ => le_rfl

theorem algebraMap_mem_truncatedSupport (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈
    (truncatedSupportFiltration k n m).F 0 :=
  (supported k _).algebraMap_mem c

theorem X_mem_truncatedSupport {m : ℕ} {v : V n} (hWitness : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (truncatedSupportFiltration k n m).F x :=
  mem_truncatedSupportFiltration_iff.2 (X_mem_supported.2 hWitness)

theorem coeffFactor_support_bound (m : ℕ) (i : Fin n) :
    HasWittDegreeBound (truncatedSupportFiltration k n m) 0 m (oneUnitWitt p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [oneUnitWitt, WittVector.coeff_mk, h, if_true]
    exact (truncatedSupportFiltration k n m).one |> fun h1 => by simpa using h1
  · simp only [oneUnitWitt, WittVector.coeff_mk, h, if_false]
    exact X_mem_truncatedSupport hj _

theorem chart_support_bound (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    HasWittDegreeBound (truncatedSupportFiltration k n m) 0 m (chart2 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : HasWittDegreeBound (truncatedSupportFiltration k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    HasWittDegreeBound.teichmuller2 (X_mem_truncatedSupport (Nat.zero_le m) 0)
  have h2 := HasWittDegreeBound.pow (coeffFactor_support_bound (p := p) (k := k) m i0) (e i)
  have h3 : HasWittDegreeBound (truncatedSupportFiltration k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else oneUnitWitt p fun j => X (i, j)) := by
    split_ifs
    · exact HasWittDegreeBound.one2
    · exact coeffFactor_support_bound m i
  have := HasWittDegreeBound.mul (HasWittDegreeBound.mul h1 h2) h3
  simpa [chart2] using this

end WittChartBounds

open WittChartBounds in
theorem arithmeticAction_eval_supported {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (act2 B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, HasWittDegreeBound (truncatedSupportFiltration k n m) 0 m (z i) := fun i j hj =>
      mem_truncatedSupportFiltration_iff.2 (hz i j hj)
  have hact := fun i => HasWittDegreeBound.act2 (algebraMap_mem_truncatedSupport m) B hz' i
  have : ev k (act2 B z) P ∈ (truncatedSupportFiltration k n m).F 0 := by
    refine Filtration2.aeval_mem_of_weight_le (truncatedSupportFiltration k n m) (truncatedSupportFiltration_mono m)
        (algebraMap_mem_truncatedSupport m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v hWitness
      have hIndexLeM : v.2 ≤ m := (mem_supported.1 hP) hWitness
      exact mem_truncatedSupportFiltration_iff.2 (mem_truncatedSupportFiltration_iff.1 (hact v.1 v.2 hIndexLeM))
    · intro a _; simp [Finsupp.weight_apply]
  exact mem_truncatedSupportFiltration_iff.1 this

theorem wittVariables_coeff_supported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (wittVariables p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk]
  exact X_mem_supported.2 hj

open WittChartBounds in
theorem chart_coeff_supported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (chart2 p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  mem_truncatedSupportFiltration_iff.1 (chart_support_bound m e i0 i j hj)

namespace WittChartBounds
variable {s : ℕ}

theorem arithmeticAction_eval_mem_filtration (Φ : Filtration2 (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, WittFilteredShifted Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : WeightedDegeneration (linearSlotWeight p) s P) :
    ev k (act2 B z) P ∈ Φ.F s := by
  refine Filtration2.aeval_mem_of_weight_le Φ hm hk (fun v => (linearSlotWeight p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := WittFilteredShifted.act2 hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [linearSlotWeight]; push_cast; ring
  · intro a ha
    rw [weight_nat_cast (w := linearSlotWeight p)]
    exact_mod_cast hP a ha

theorem algebraMap_mem_weight_filtration_zero (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (weightFiltration2 k u).F 0 := by
  rw [algebraMap_eq]; exact C_mem_weightFiltration u c

theorem coeffFactor_chart_weight_bound (m : ℕ) (i : Fin n) :
    WittFilteredShifted (weightFiltration2 k fun v : V n => (tailSlotWeight p v : ℤ)) 0 m
      (oneUnitWitt p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [oneUnitWitt, WittVector.coeff_mk, if_true]
    simpa using (weightFiltration2 k fun v : V n => (tailSlotWeight p v : ℤ)).one
  · simp only [oneUnitWitt, WittVector.coeff_mk, h, if_false]
    convert X_mem_weightFiltration (R := k) (fun v : V n => (tailSlotWeight p v : ℤ)) (i, j) using 2
    simp [tailSlotWeight, h]

theorem chart_shifted_weight_bound (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    WittFilteredShifted (weightFiltration2 k fun v : V n => (tailSlotWeight p v : ℤ)) 1 m
      (chart2 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := weightFiltration_monotone (R := k) fun v : V n => (tailSlotWeight p v : ℤ)
  have h1 : WittFilteredShifted (weightFiltration2 k fun v : V n => (tailSlotWeight p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine HasWittDegreeBound.toR hm (HasWittDegreeBound.teichmuller2 ?_)
    convert X_mem_weightFiltration (R := k) (fun v : V n => (tailSlotWeight p v : ℤ)) (i, 0) using 2
    simp [tailSlotWeight]
  have h2 := WittFilteredShifted.pow hm (coeffFactor_chart_weight_bound (p := p) (k := k) m i0) (e i)
  have h3 : WittFilteredShifted (weightFiltration2 k fun v : V n => (tailSlotWeight p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else oneUnitWitt p fun j => X (i, j)) := by
    split_ifs
    · exact HasWittDegreeBound.toR hm HasWittDegreeBound.one2
    · exact coeffFactor_chart_weight_bound m i
  have := WittFilteredShifted.mul hm (WittFilteredShifted.mul hm h1 h2) h3
  simpa [chart2] using this

theorem coeffFactor_neg_slot_weight_bound (m : ℕ) (i one_le_I_two : Fin n) :
    HasWittDegreeBound (weightFiltration2 k fun v : V n => -(w0 i v : ℤ)) 0 m
      (oneUnitWitt p fun j => (X (one_le_I_two, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [oneUnitWitt, WittVector.coeff_mk, if_true]
    simpa using (weightFiltration2 k fun v : V n => -(w0 i v : ℤ)).one
  · simp only [oneUnitWitt, WittVector.coeff_mk, h, if_false]
    convert X_mem_weightFiltration (R := k) (fun v : V n => -(w0 i v : ℤ)) (one_le_I_two, j) using 2
    simp [w0, h]

theorem chart_neg_slot_weight_bound (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    HasWittDegreeBound (weightFiltration2 k fun v : V n => -(w0 i v : ℤ)) (if i' = i then -1 else 0) m
      (chart2 p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : HasWittDegreeBound (weightFiltration2 k fun v : V n => -(w0 i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine HasWittDegreeBound.teichmuller2 ?_
    convert X_mem_weightFiltration (R := k) (fun v : V n => -(w0 i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [w0, h]
  have h2 := HasWittDegreeBound.pow (coeffFactor_neg_slot_weight_bound (p := p) (k := k) m i i0) (e i')
  have h3 : HasWittDegreeBound (weightFiltration2 k fun v : V n => -(w0 i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else oneUnitWitt p fun j => X (i', j)) := by
    split_ifs
    · exact HasWittDegreeBound.one2
    · exact coeffFactor_neg_slot_weight_bound m i i'
  have := HasWittDegreeBound.mul (HasWittDegreeBound.mul h1 h2) h3
  simpa [chart2] using this

end WittChartBounds

open WittChartBounds in
theorem arithmeticAction_weighted_degree_le (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : WeightedDegeneration (linearSlotWeight p) s P) : WeightedDegeneration (linearSlotWeight p) s (ev k
        (act2 B (wittVariables p k)) P) := by
  have hz : ∀ i m, WittFilteredShifted (weightFiltration2 k fun v : V n => (linearSlotWeight p v : ℤ)) 1 m (wittVariables p k i) := by
    intro i m j _
    simp only [wittVariables, WittVector.coeff_mk]
    convert X_mem_weightFiltration (R := k) (fun v : V n => (linearSlotWeight p v : ℤ)) (i, j) using 2
    simp only [linearSlotWeight]; push_cast; ring
  exact mem_weightFiltration_iff_degree.1 (arithmeticAction_eval_mem_filtration _ (weightFiltration_monotone _)
      (algebraMap_mem_weight_filtration_zero _) B _ hz hP)

open WittChartBounds in
theorem chart_eval_weighted_degree_le (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : WeightedDegeneration (linearSlotWeight p) s P) :
    WeightedDegeneration (tailSlotWeight p) s (ev k (act2 B (chart2 p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  mem_weightFiltration_iff_degree.1 (arithmeticAction_eval_mem_filtration _ (weightFiltration_monotone _)
      (algebraMap_mem_weight_filtration_zero _) B _
    (fun i m => chart_shifted_weight_bound m e i0 i) hP)

open WittChartBounds in
theorem chart_eval_slot_weight_ge (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : WeightedOrderAtLeast (copyWeight p i) μ (ev k (act2 B (wittVariables p k)) P)) :
    WeightedOrderAtLeast (w0 i) μ (ev k (act2 B (chart2 p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := chart2 p e i0 (X : V n → MvPolynomial (V n) k) with hDef9
  have heq : ev k (act2 B z) P = ev k z (ev k (act2 B (wittVariables p k)) P) := by
    rw [ev_map_eq]; simp only [map_arithmeticAction, map_ev_wittVariables]
  rw [heq]
  refine mem_negWeightFiltration_iff_order.1 ?_
  refine Filtration2.aeval_mem_of_weight_le _ (weightFiltration_monotone _) (algebraMap_mem_weight_filtration_zero _)
      (fun v => -(copyWeight p i v : ℤ)) _ (-μ) _ ?_
    (mem_weightFiltration_iff.1 (mem_negWeightFiltration_iff_order.2 hP))
  intro v _
  have := chart_neg_slot_weight_bound (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [copyWeight, h]

end WittAuxiliary
