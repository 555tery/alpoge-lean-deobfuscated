/- Reading edition
Uses controlled approximations and equality of genera to prove preservation of effective
divisor bounds, then extends preservation to all divisors under good reduction.
-/

module
public import P.Arithmetic.G.GoodReductionPointSpecialization
public import P.Arithmetic.D.DivisorSpecializationAndReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]

variable {sp : Place2 k L → Place2 residueField6 boundedField}

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
private theorem prod_exp_eq_exp_sum {ι : Type} (s : Finset ι) (x : ι → ℤ) :
    ∏ i ∈ s, WithZero.exp (x i) = WithZero.exp (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, WithZero.exp_add]

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
private theorem valuation_pow_le_exp_neg {P : Place2 k L} {a : L} (ha : P.1 a < 1) (n : ℕ) :
    P.1 (a ^ n) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, show -(n : ℤ) = n • (-1 : ℤ) by simp, WithZero.exp_nsmul]
  exact pow_le_pow_left₀ zero_le (DivisorTheory.lt_one_iff_le_exp_neg_one.1 ha) n

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
private theorem map_domain_apply_eq_fiber_sum (D : Divisor3 k L) (Q : Place2 residueField6 boundedField) [DecidableEq (Place2 residueField6 boundedField)] :
    D.mapDomain sp Q = ∑ P ∈ D.support, if sp P = Q then D P else 0 := by
  simp [Finsupp.mapDomain, Finsupp.single_apply, Finsupp.sum]

theorem reduction_mem_stage_of_effective (hg : genus2 k L = genus2 residueField6 boundedField) (homogeneous_eq_span_variable_pow : ∀ Q : Place2 residueField6 boundedField, ∃ t : L,
      R.IsGoodReductionParameter t ∧ Q.1 (R.residueMap8 t) ≤ 1 ∧ ∀ P, R.IsCompatiblePointReduction t P Q → sp P = Q)
    {D : Divisor3 k L} (hD : 0 ≤ D) {f : L} (hf : f ∈ combinedStageValue D) : R.residueMap8 f ∈ combinedStageValue (D.mapDomain sp) := by
  classical
  by_cases hResult3 : f ∈ R.W
  swap
  · rw [reduce_of_not_mem hResult3]
    exact zero_mem _
  refine mem_riemann_roch_iff_valuation_le.2 fun Q => ?_
  obtain ⟨t, ht, hQ, hApproxDist⟩ := homogeneous_eq_span_variable_pow Q
  set S := D.support.filter fun P => P.1 t ≤ 1 with hS
  have hloc : ∀ P ∈ S, ∃ a ∈ affineRegularRing k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.residueMap8 a ≠ 0 ∧
      Q.ord2 (R.residueMap8 a) = if R.IsCompatiblePointReduction t P Q then 1 else 0 := fun P hP =>
    ht.exists_regular_order_indicator hg (Finset.mem_filter.1 hP).2 hQ
  choose! a hAbsLe haCondition haAux4 ha0 hQEstimate using hloc
  have hEstimate20 : ∀ P, ((D P).toNat : ℤ) = D P := fun P => Int.toNat_of_nonneg (hD P)
  have hgA : f * ∏ P ∈ S, a P ^ (D P).toNat ∈ affineRegularRing k t := by
    refine mem_affine_regular_ring.2 fun P' hP' => ?_
    rw [map_mul, map_prod]
    by_cases hNotMemFilter : P' ∈ S
    · rw [← Finset.mul_prod_erase S _ hNotMemFilter]
      have h2 : P'.1 (a P' ^ (D P').toNat) ≤ WithZero.exp (-(D P')) := by
        simpa [hEstimate20] using valuation_pow_le_exp_neg (haAux4 P' hNotMemFilter) (D P').toNat
      have h3 : ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat) ≤ 1 := Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (mem_affine_regular_ring.1 (hAbsLe P (Finset.mem_of_mem_erase hP)) P' hP') _
      calc P'.1 f * (P'.1 (a P' ^ (D P').toNat) * ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat))
          ≤ WithZero.exp (D P') * (WithZero.exp (-(D P')) * 1) :=
            mul_le_mul' (mem_riemann_roch_iff_valuation_le.1 hf P') (mul_le_mul' h2 h3)
        _ = 1 := by rw [mul_one, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    · have hDBound3 : D P' = 0 := by
        by_contra h
        exact hNotMemFilter (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hP'⟩)
      have h1 : P'.1 f ≤ 1 := by simpa [hDBound3] using mem_riemann_roch_iff_valuation_le.1 hf P'
      exact mul_le_one' h1 (Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (mem_affine_regular_ring.1 (hAbsLe P hP) P' hP') _)
  have hpW : ∀ P ∈ S, a P ^ (D P).toNat ∈ R.W := fun P hP => pow_mem (haCondition P hP) _
  have hDivCancel := mem_affine_regular_ring.1 (ht.reduce_mem_integral_closure hgA) Q hQ
  rw [reduce_mul3 hResult3 (prod_mem hpW), reduce_prod hpW, map_mul, map_prod] at hDivCancel
  let c : Place2 k L → ℤ := fun P => if R.IsCompatiblePointReduction t P Q then D P else 0
  have hfac : ∀ P ∈ S, Q.1 (R.residueMap8 (a P ^ (D P).toNat)) = WithZero.exp (-c P) := by
    intro P hP
    rw [reduce_pow2, map_pow, Q.v_eq_sum_V (ha0 P hP), hQEstimate P hP, ← WithZero.exp_nsmul]
    congr 1
    by_cases hN : R.IsCompatiblePointReduction t P Q
    · simp [c, hN, hEstimate20]
    · simp [c, hN]
  rw [Finset.prod_congr rfl hfac, prod_exp_eq_exp_sum, Finset.sum_neg_distrib] at hDivCancel
  have hc : ∑ P ∈ S, c P ≤ D.mapDomain sp Q := by
    rw [map_domain_apply_eq_fiber_sum]
    calc ∑ P ∈ S, c P ≤ ∑ P ∈ S, if sp P = Q then D P else 0 := Finset.sum_le_sum fun P _ => by
          by_cases hN : R.IsCompatiblePointReduction t P Q
          · simp [c, hN, hApproxDist P hN]
          · simp only [c, hN, ite_false]
            split_ifs
            · exact hD P
            · exact le_rfl
      _ ≤ ∑ P ∈ D.support, if sp P = Q then D P else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => by
            split_ifs
            · exact hD P
            · exact le_rfl
  calc Q.1 (R.residueMap8 f)
      = Q.1 (R.residueMap8 f) * WithZero.exp (-∑ P ∈ S, c P) * WithZero.exp (∑ P ∈ S, c P) := by
        rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
    _ ≤ 1 * WithZero.exp (∑ P ∈ S, c P) := mul_le_mul' hDivCancel le_rfl
    _ ≤ WithZero.exp (D.mapDomain sp Q) := by rw [one_mul]; exact WithZero.exp_le_exp.2 hc

theorem IsGoodReduction.preserves_stage_values_of_effective (h : R.IsGoodReduction)
    (homogeneous_eq_span_variable_pow : ∀ D : Divisor3 k L, 0 ≤ D → ∀ f ∈ combinedStageValue D, R.residueMap8 f ∈ combinedStageValue (D.mapDomain sp)) : R.preservesStageValues sp := by
  intro D f hf
  by_cases hResult3 : f ∈ R.W
  swap
  · rw [reduce_of_not_mem hResult3]
    exact zero_mem _
  obtain ⟨t, ht⟩ := h.exists_base_element
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Place2 k L))
  set E : Divisor3 k L := D⁻ + (2 * genus2 k L) • point2 P₀ with hE
  have hPoint4 : 0 ≤ (2 * genus2 k L) • point2 P₀ := nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) _
  have hENonneg : 0 ≤ E := add_nonneg (negPart_nonneg D) hPoint4
  have hWeightEq11 : 2 * (genus2 k L : ℤ) ≤ E.degree := by
    have := DivisorTheory.degree_nonneg2 (negPart_nonneg D)
    rw [hE, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one]
    push_cast
    omega
  have hDE : 0 ≤ D + E := by
    rw [hE, ← add_assoc]
    refine add_nonneg ?_ hPoint4
    have := neg_le_negPart D
    rwa [neg_le_iff_add_nonneg, add_comm] at this
  have hMapDegree : (E.mapDomain sp).degree = E.degree := degree_map_domain2 sp E
  have hres : R.reducedSubmodule (combinedStageValue E) = combinedStageValue (E.mapDomain sp) := by
    refine ht.reduced_submodule_eq_of_finrank_le (homogeneous_eq_span_variable_pow E hENonneg) ?_
    have h1 := riemann_roch_eq_of_degree_ge (k := k) (L := L) (D := E) (by omega)
    have h2 := riemann_roch_eq_of_degree_ge (k := residueField6) (L := boundedField) (D := E.mapDomain sp) (by rw [hMapDegree, ← h.genusEq]; omega)
    rw [← h.genusEq, hMapDegree] at h2
    unfold divisorSpaceDimension at h1 h2
    omega
  refine mem_riemann_roch_iff_valuation_le.2 fun Q => ?_
  obtain ⟨ub, hUpperBound7, hubNe, hUpperSpec⟩ := exists_section_attaining_orders (k := residueField6) (L := boundedField) (D := E.mapDomain sp)
    (by rw [hMapDegree, ← h.genusEq]; exact hWeightEq11) {Q}
  obtain ⟨u, huMem, hMemW3, rfl⟩ := mem_reducedSubmodule_iff.1 (hres ▸ hUpperBound7)
  have hfu := homogeneous_eq_span_variable_pow (D + E) hDE (f * u) (mul_mem_combinedStageValue hf huMem)
  rw [reduce_mul3 hResult3 hMemW3, Finsupp.mapDomain_add] at hfu
  have hQ := mem_riemann_roch_iff_valuation_le.1 hfu Q
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add, Q.v_eq_sum_V hubNe, hUpperSpec Q (Finset.mem_singleton_self Q),
    neg_neg] at hQ
  exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 WithZero.exp_ne_zero)).1 hQ

theorem IsGoodReduction.exists_preserving_specialization (h : R.IsGoodReduction) : ∃ sp, R.preservesStageValues sp := by
  obtain ⟨sp, homogeneous_eq_span_variable_pow⟩ := h.exists_specialization_map
  exact ⟨sp, h.preserves_stage_values_of_effective fun _ hD _ hf => reduction_mem_stage_of_effective h.genusEq homogeneous_eq_span_variable_pow hD hf⟩

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
