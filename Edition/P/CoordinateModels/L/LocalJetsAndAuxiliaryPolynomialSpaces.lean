/- Reading edition
Defines auxiliary polynomial spaces using slot weights and local jet conditions, then
proves multiplication, differentiation and homogeneous extraction results for these
spaces.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import P.CoordinateModels.P.PrimeLatticeDistanceConstraints

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

abbrev constantDepth (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def localJetTuple (v : Fin 3) (e : ℕ) : CoordinateFamily p (Fin 2) (CoordPolynomial K (constantDepth 3 (m + 1))) :=
  ![sig v e (wittVariables p (constantDepth 3 (m + 1)) K) 0, sig v e (wittVariables p (constantDepth 3 (m + 1)) K) 1]

def parameterCoord : CoordIndex (constantDepth 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def supportLowerBound (s : ℝ) : Submodule K (CoordPolynomial K (constantDepth 3 (m + 1))) :=
    restrictSupport K {a | s ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m}

def vanishingConditions (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  ⨅ I : WittMultiIndex (constantDepth 2 (m + 1)), (supportLowerBound p K m (g - (e + m + 1) * indexWeight p 1 I)).comap
    ((ev K _ (localJetTuple p K m v e)).toLinearMap ∘ₗ D p K I)

def hasSizeBound (r : ℕ) (l T s : ℝ) : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  (⨅ i : Fin 2, weightAtMost p _ K (indicatorWeight2 {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), vanishingConditions p K m v e (T * ((e - 1) * l - s * e))

def auxiliaryProductSpace (r : ℕ) (l T s δ : ℝ) : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ hasSizeBound p K m r l T s, ∃ A ∈ weightAtMost p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : CoordPolynomial K (constantDepth 2 (m + 1))}

theorem mem_vanishingConditions_iff {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ vanishingConditions p K m v e g ↔
    ∀ I, ev K _ (localJetTuple p K m v e) (D p K I P) ∈ supportLowerBound p K m (g - (e + m + 1) * indexWeight p 1 I) := by
  simp [vanishingConditions, Submodule.mem_iInf]

theorem mem_auxiliary_space_iff : P ∈ hasSizeBound p K m r l T s ↔ (∀ i : Fin 2, P ∈ weightAtMost p _ K
    (indicatorWeight2 {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ vanishingConditions p K m v e (T * ((e - 1) * l - s * e)) := by
  simp [hasSizeBound, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem mem_middle_order_ge_iff {Q : CoordPolynomial K (constantDepth 3 (m + 1))} :
    Q ∈ supportLowerBound p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem mem_middle_order_ge_of_le {Q : CoordPolynomial K (constantDepth 3 (m + 1))} (h :
    Q ∈ supportLowerBound p K m s) (hs : s' ≤ s) :
    Q ∈ supportLowerBound p K m s' :=
  mem_middle_order_ge_iff.2 fun a ha => hs.trans (mem_middle_order_ge_iff.1 h a ha)

omit [Fact p.Prime] in
private theorem mem_middle_order_ge_of_nonpos (Q : CoordPolynomial K (constantDepth 3 (m + 1))) (hs : s ≤ 0) :
    Q ∈ supportLowerBound p K m s :=
  mem_middle_order_ge_iff.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem mul_mem_middle_order_ge {Q R : CoordPolynomial K (constantDepth 3 (m + 1))} (h :
    Q ∈ supportLowerBound p K m s) (h' : R ∈ supportLowerBound p K m s') :
    Q * R ∈ supportLowerBound p K m (s + s') := by
  refine mem_middle_order_ge_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (mem_middle_order_ge_iff.1 h b hb) (mem_middle_order_ge_iff.1 h' c hc)

private theorem mem_weight_le_of_le {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K dep}
    (h : Q ∈ weightAtMost p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hγ

private theorem one_mem_weight_le_zero {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (p := p) (ω := ω) (γ := 0) (Q := (0 : CoordPolynomial K dep)) (zero_mem _) 0

private theorem unit_index_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) : 0 ≤ indexWeight p 1 a :=
  indexWeight_nonneg (fun _ => zero_le_one) a

private theorem mem_local_jet_space_of_le {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ vanishingConditions p K m v e g) (hg : g' ≤ g) :
    P ∈ vanishingConditions p K m v e g' :=
  mem_vanishingConditions_iff.2 fun I => mem_middle_order_ge_of_le (mem_vanishingConditions_iff.1 h I) (by linarith)

private theorem mem_local_jet_space_zero (v : Fin 3) (e : ℕ) (P : CoordPolynomial K (constantDepth 2 (m + 1))) :
    P ∈ vanishingConditions p K m v e 0 := by
  refine mem_vanishingConditions_iff.2 fun I => mem_middle_order_ge_of_nonpos _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * indexWeight p 1 I := mul_nonneg (by positivity) (unit_index_weight_nonneg I)
  linarith

theorem mul_mem_local_jet_space {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ vanishingConditions p K m v e g) (h' :
    P' ∈ vanishingConditions p K m v e g') :
    P * P' ∈ vanishingConditions p K m v e (g + g') := by
  refine mem_vanishingConditions_iff.2 fun I => ?_
  rw [diff_mul, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : indexWeight p 1 I = indexWeight p 1 q.1 + indexWeight p 1 q.2 := by
    rw [← multiIndexWeight_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine mem_middle_order_ge_of_le (mul_mem_middle_order_ge (mem_vanishingConditions_iff.1 h q.1)
      (mem_vanishingConditions_iff.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring

theorem derivative_vanishingConditions {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ vanishingConditions p K m v e g)
    (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    D p K I P ∈ vanishingConditions p K m v e (g - (e + m + 1) * indexWeight p 1 I) := by
  refine mem_vanishingConditions_iff.2 fun J => ?_
  rw [← Module.End.mul_apply, diff_mul_diff_eq_sum, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (mem_middle_order_ge_of_le (mem_vanishingConditions_iff.1 h L) (le_of_eq ?_))
  have hSlotDegreeEq : slotDegree p L = slotDegree p J + slotDegree p I := by simpa using hL
  have hIndexWeightEq : indexWeight p 1 L = indexWeight p 1 J + indexWeight p 1 I := by
    simp only [indexWeight_eq_sum, hSlotDegreeEq, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hIndexWeightEq]; ring

theorem one_mem_auxiliary_space_zero : (1 : CoordPolynomial K (constantDepth 2 (m + 1))) ∈ hasSizeBound p K m r l 0 s := by
  refine mem_auxiliary_space_iff.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact one_mem_weight_le_zero
  · rw [zero_mul]; exact mem_local_jet_space_zero v e 1

theorem mul_mem_auxiliary_space (h : P ∈ hasSizeBound p K m r l T s) (h' : P' ∈ hasSizeBound p K m r l T' s) :
    P * P' ∈ hasSizeBound p K m r l (T + T') s := by
  obtain ⟨hd, hWitness⟩ := mem_auxiliary_space_iff.1 h
  obtain ⟨hd', hv'⟩ := mem_auxiliary_space_iff.1 h'
  refine mem_auxiliary_space_iff.2 ⟨fun i => ?_, fun v e he preliminary_input_proof => ?_⟩
  · rw [add_mul]; exact mul_mem_weightAtMost (hd i) (hd' i)
  · rw [add_mul]; exact mul_mem_local_jet_space (hWitness v e he preliminary_input_proof) (hv' v e he preliminary_input_proof)

theorem diff_mem_auxiliary_space (h : P ∈ hasSizeBound p K m r l T s) {I : WittMultiIndex (constantDepth 2 (m +
    1))} (hI : 2 * (m + 1) * indexWeight p 1 I ≤ T) :
    D p K I P ∈ hasSizeBound p K m r l T (s + 1) := by
  obtain ⟨hd, hWitness⟩ := mem_auxiliary_space_iff.1 h
  have hI0 : 0 ≤ indexWeight p 1 I := unit_index_weight_nonneg I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine mem_auxiliary_space_iff.2 ⟨fun i => mem_weight_le_of_le (deriv_mem_weightedDegLe I (hd i)) ?_,
      fun v e he preliminary_input_proof => mem_local_jet_space_of_le (derivative_vanishingConditions
      (hWitness v e he preliminary_input_proof) I) ?_⟩
  · have : 0 ≤ indexWeight p (indicatorWeight2 {i}) I :=
      indexWeight_nonneg (fun l => by unfold indicatorWeight2; split_ifs <;> norm_num) I
    linarith
  · have hOneLeE4 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     indexWeight p 1 I ≤ 2 * (m + 1) * e * indexWeight p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * indexWeight p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith

theorem auxiliary_space_le_of_scale_gap (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    hasSizeBound p K m r l T' s ≤ hasSizeBound p K m r l T (s + 1) := by
  intro P h
  obtain ⟨hIndexWeightEq, hWitness⟩ := mem_auxiliary_space_iff.1 h
  refine mem_auxiliary_space_iff.2 ⟨fun i => mem_weight_le_of_le (hIndexWeightEq i) ?_,
      fun v e he preliminary_input_proof => mem_local_jet_space_of_le (hWitness v e he preliminary_input_proof) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have hOneLeE4 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith

theorem auxiliary_space_le_weight_le : hasSizeBound p K m r l T s ≤ weightAtMost p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := mem_auxiliary_space_iff.1 h
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have hsum : indexWeight p 1 a = indexWeight p (indicatorWeight2 {0}) a + indexWeight p (indicatorWeight2 {1}) a := by
    simp [indexWeight_eq_sum, indicatorWeight2, Fin.sum_univ_two]
  have h0 := mem_weightAtMost_iff.1 (hd 0) a ha
  have h1 := mem_weightAtMost_iff.1 (hd 1) a ha
  linarith

variable (p m) in
private def outerSlotWeight (v : CoordIndex (constantDepth 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem slot_filtration_bound (σ : ℤ) (t : Fin 3) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v) (if t =
        1 then 0 else σ) m (wittVariables p (constantDepth 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < constantDepth 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : CoordIndex (constantDepth 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (wittVariables p (constantDepth 3 (m + 1)) K t).coeff j = X w := by
    rw [wittVariables, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * outerSlotWeight p m w := by
    by_cases ht : t = 1 <;> simp [outerSlotWeight, w, ht]
  rw [hc, hw]
  exact WittAuxiliary.X_mem_weightFiltration (R := K) (fun v => σ * outerSlotWeight p m v) w

private theorem coordinate_filtration_bound (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v =>
        σ * outerSlotWeight p m v) σ m (localJetTuple p K m v e i) := by
  have h0 := slot_filtration_bound (p := p) (K := K) (m := m) σ 0
  have h1 := slot_filtration_bound (p := p) (K := K) (m := m) σ 1
  have h2 := slot_filtration_bound (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).of_eq2 (δ := σ) (by ring)
  have hsub := hl.add h0.neg2
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]

private theorem eval_monomial_outer_weight {v : Fin 3} {e : ℕ} {a : WittMultiIndex (constantDepth 2 (m + 1))} {c : K}
    {b : WittMultiIndex (constantDepth 3 (m + 1))} (hb : b ∈ (ev K _ (localJetTuple p K m v e) (monomial a c)).support) :
    Finsupp.weight (outerSlotWeight p m) b = ∑ i, (slotDegree p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (outerSlotWeight p m) b ≤ σ * ∑ i, (slotDegree p a i : ℤ) := by
    intro σ
    have hEvalMonomialMem : ev K _ (localJetTuple p K m v e) (monomial a c) ∈
        (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v).F (σ * ∑ i, (slotDegree p a i : ℤ)) := by
      refine ev_mem_filtration_of_slot_bound (K := K) (dep := constantDepth 2 (m + 1))
          (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v)
          (WittAuxiliary.weightFiltration_monotone _)
        (fun c => ?_) (z := localJetTuple p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ c
      · exact coordinate_filtration_bound σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittAuxiliary.mem_weightFiltration_iff.1 hEvalMonomialMem b hb
    have hσ : Finsupp.weight (fun v => σ * outerSlotWeight p m v) b = σ * Finsupp.weight (outerSlotWeight p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem weight_of_mem_jet_diff_support {v : Fin 3} {e : ℕ} {I : WittMultiIndex (constantDepth 2 (m +
    1))} {b : WittMultiIndex (constantDepth 3 (m + 1))}
    (hb : b ∈ (ev K _ (localJetTuple p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, indexWeight p 1 a = (Finsupp.weight (outerSlotWeight p m) b : ℤ) * ((p : ℝ) / (p :
        ℝ) ^ (m + 1)) + indexWeight p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, hSlotDegreeEq⟩ := slot_degree_of_mem_diff_support ha'
  refine ⟨a, ha, ?_⟩
  rw [eval_monomial_outer_weight hb']
  simp only [indexWeight_eq_sum, hSlotDegreeEq, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem homogeneous_part_mem_local_jet_space {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ vanishingConditions p K m v e g)
    (hP : ∀ a ∈ P.support, indexWeight p 1 a = γ) (hP' : ∀ a ∈ P'.support, indexWeight p 1 a ≠ γ) :
        P ∈ vanishingConditions p K m v e g := by
  refine mem_vanishingConditions_iff.2 fun I => mem_middle_order_ge_iff.2 fun b hb =>
      mem_middle_order_ge_iff.1 (mem_vanishingConditions_iff.1 h I) b ?_
  have hb' : b ∉ (ev K _ (localJetTuple p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := weight_of_mem_jet_diff_support hb
    obtain ⟨a', ha', hd'⟩ := weight_of_mem_jet_diff_support hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

theorem exists_nonzero_homogeneous_auxiliary (h : P ∈ hasSizeBound p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ hasSizeBound p K m r l T s ∧ P₁ ∈ exactWeight p _ K 1 γ := by
  classical
  obtain ⟨hd, hWitness⟩ := mem_auxiliary_space_iff.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * coordWeight p v) (indexWeight p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if indexWeight p 1 a = indexWeight p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, indexWeight p 1 a = indexWeight p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hIndexWeightNe : ∀ a ∈ (P - P₁).support, indexWeight p 1 a ≠ indexWeight p 1 a₀ := fun a ha hIndexWeightEq => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hIndexWeightEq, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, indexWeight p 1 a₀, fun hz => ?_, mem_auxiliary_space_iff.2 ⟨fun i => ?_, fun v e he preliminary_input_proof => ?_⟩,
    mem_exactWeight_iff.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact mem_weightAtMost_iff.2 fun a ha => mem_weightAtMost_iff.1 (hd i) a (hsupp a ha).2
  · refine homogeneous_part_mem_local_jet_space (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hIndexWeightNe
    rw [add_sub_cancel]
    exact hWitness v e he preliminary_input_proof

theorem mul_mem_auxiliary_product_space (h : P ∈ auxiliaryProductSpace p K m r l T s δ) (h' :
    P' ∈ auxiliaryProductSpace p K m r l T' s δ') :
    P * P' ∈ auxiliaryProductSpace p K m r l (T + T') s (δ + δ') := by
  have hmul : auxiliaryProductSpace p K m r l T s δ * auxiliaryProductSpace p K m r l T' s δ' ≤
      auxiliaryProductSpace p K m r l (T + T') s (δ + δ') := by
    rw [auxiliaryProductSpace, auxiliaryProductSpace, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', mul_mem_auxiliary_space hQ hQ', A * A', mul_mem_weightAtMost hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')

theorem pow_mem_auxiliary_product_space (h : P ∈ auxiliaryProductSpace p K m r l T s δ) (k : ℕ) : P ^ k ∈
    auxiliaryProductSpace p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, one_mem_auxiliary_space_zero, 1, one_mem_weight_le_zero, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact mul_mem_auxiliary_product_space ih h

theorem auxiliary_product_space_mono (h : hasSizeBound p K m r l T s ≤ hasSizeBound p K m r l T' s') (hδ : δ ≤ δ') :
    auxiliaryProductSpace p K m r l T s δ ≤ auxiliaryProductSpace p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, mem_weight_le_of_le hA hδ, rfl⟩

end AuxiliaryTheory.CoordinateModels.WittPolynomials
