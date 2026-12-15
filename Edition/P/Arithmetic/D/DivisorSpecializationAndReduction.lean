/- Reading edition
Proves degree preservation under divisor specialization, identifies reduced principal
divisors and sufficiently large Riemann–Roch spaces under compatibility hypotheses, and
gives a good reduction parameter criterion.
-/

module
public import P.Arithmetic.G.GoodReductionRiemannRochLifts
import P.Arithmetic.R.RiemannRochGenerationByTwoSections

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
theorem degree_map_domain2 (sp : Place2 k L → Place2 residueField6 boundedField) (D : Divisor3 k L) : (D.mapDomain sp).degree = D.degree :=
  Finsupp.degree_mapDomain sp D

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
theorem map_domain_nonneg_and_coeff_le (sp : Place2 k L → Place2 residueField6 boundedField) {D : Divisor3 k L} (hD : 0 ≤ D) (P : Place2 k L) :
    0 ≤ D.mapDomain sp ∧ D P ≤ D.mapDomain sp (sp P) := by
  classical
  refine ⟨Finsupp.mapDomain_nonneg hD, ?_⟩
  have hRest : 0 ≤ D - Finsupp.single P (D P) := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · simp
    · simpa [Finsupp.single_apply, hQ.symm] using hD Q
  have hsplit : D = Finsupp.single P (D P) + (D - Finsupp.single P (D P)) := by abel
  have e := congrArg (fun E => E.mapDomain sp (sp P)) hsplit
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
    Finsupp.single_eq_same] at e
  have := Finsupp.mapDomain_nonneg (f := sp) hRest (sp P)
  rw [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem preservesStageValues.principal_divisor_reduce_eq (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) {f : L} (hf : R.valuation4 f = 1) :
    principalDivisorOfFunction residueField6 (R.residueMap8 f) = (principalDivisorOfFunction k f).mapDomain sp := by
  have hfb : R.residueMap8 f ≠ 0 := reduce_ne_zero_iff_valuation_eq_one.2 hf
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hfb reduce_zero2
  have hmem : f ∈ combinedStageValue (-principalDivisorOfFunction k f) := (mem_riemann_roch_iff_effective hfNe).2 (by simp)
  have hle := (mem_riemann_roch_iff_effective hfb).1 (homogeneous_eq_span_variable_pow _ f hmem)
  have hn : Finsupp.mapDomain sp (-principalDivisorOfFunction k f) = -Finsupp.mapDomain sp (principalDivisorOfFunction k f) :=
    map_neg (Finsupp.mapDomain.addMonoidHom sp) _
  rw [hn] at hle
  have e := divisor_eq_of_le_of_degree_ge (D := -principalDivisorOfFunction residueField6 (R.residueMap8 f)) (E := -(principalDivisorOfFunction k f).mapDomain sp)
    (by rw [← sub_nonneg, sub_neg_eq_add]; simpa [add_comm] using hle)
    (by rw [map_neg, map_neg, degree_map_domain2, degree_principal_divisor, degree_principal_divisor])
  exact neg_inj.1 e

theorem preservesStageValues.pole_divisor_reduce_eq (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) {t : L} (ht : R.IsGoodReductionParameter t) :
    (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻ = (principalDivisorOfFunction k t)⁻.mapDomain sp := by
  have htBound5 : R.residueMap8 t ≠ 0 := fun e => ht.transcendental (e ▸ isAlgebraic_zero)
  have hle := (mem_riemann_roch_iff_effective htBound5).1 (homogeneous_eq_span_variable_pow _ t (mem_riemannRoch_pole_divisor t))
  refine divisor_eq_of_le_of_degree_ge ?_ (by rw [degree_map_domain2, ht.pole_degree_eq])
  rw [negPart_def]
  refine sup_le ?_ (Finsupp.mapDomain_nonneg (negPart_nonneg _))
  rw [← sub_nonneg, sub_neg_eq_add]
  simpa [add_comm] using hle

theorem IsGoodReduction.riemann_roch_dim_map_domain_eq (h : R.IsGoodReduction) {D : Divisor3 k L}
    (hD : 2 * (genus2 k L : ℤ) - 1 ≤ D.degree) : divisorSpaceDimension (D.mapDomain sp) = divisorSpaceDimension D := by
  have e₁ := riemann_roch_eq_of_degree_ge hD
  have e₂ := riemann_roch_eq_of_degree_ge (k := residueField6) (L := boundedField) (D := D.mapDomain sp)
    (by rw [degree_map_domain2, ← h.genusEq]; exact hD)
  rw [degree_map_domain2, ← h.genusEq] at e₂
  omega

theorem preservesStageValues.reduced_riemann_roch_eq (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) (h : R.IsGoodReduction) {D : Divisor3 k L}
    (hD : 2 * (genus2 k L : ℤ) - 1 ≤ D.degree) : R.reducedSubmodule (combinedStageValue D) = combinedStageValue (D.mapDomain sp) := by
  obtain ⟨t, ht⟩ := h.exists_base_element
  exact ht.reduced_submodule_eq_of_finrank_le (fun f hf => homogeneous_eq_span_variable_pow D f hf) (h.riemann_roch_dim_map_domain_eq hD).le

theorem preservesStageValues.order_eq_of_reduced_order_eq (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) {D : Divisor3 k L} {s : L}
    (hs : s ∈ combinedStageValue D) (h0 : R.residueMap8 s ≠ 0) {P : Place2 k L}
    (hP : (sp P).ord2 (R.residueMap8 s) = -D.mapDomain sp (sp P)) : P.ord2 s = -D P := by
  have hWitness : R.valuation4 s = 1 := reduce_ne_zero_iff_valuation_eq_one.1 h0
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0 reduce_zero2
  have hE : 0 ≤ principalDivisorOfFunction k s + D := (mem_riemann_roch_iff_effective hs0).1 hs
  have key := (map_domain_nonneg_and_coeff_le sp hE P).2
  rw [Finsupp.mapDomain_add, ← homogeneous_eq_span_variable_pow.principal_divisor_reduce_eq hWitness, Finsupp.add_apply, Finsupp.add_apply, principal_divisor_apply,
    principal_divisor_apply, hP] at key
  have lo := (mem_riemann_roch_iff_neg_le_order hs0).1 hs P
  omega

theorem good_parameter_of_pole_degree_le {x : L} (hx : Transcendental residueField6 (R.residueMap8 x)) {D : Divisor3 k L} (hD : 0 ≤ D)
    (hm : x ∈ combinedStageValue D) (hd : D.degree ≤ (principalDivisorOfFunction residueField6 (R.residueMap8 x))⁻.degree) : R.IsGoodReductionParameter x := by
  have hWitness := valuation_eq_one_of_transcendental hx
  have hxk : Transcendental k x := transcendental_of_residue_transcendental hx
  have hx0 : x ≠ 0 := fun e => hxk (e ▸ isAlgebraic_zero)
  refine ⟨mem_iff_valuation_le_one.2 hWitness.le, hx, le_antisymm (finrank_residue_le_finrank hx) ?_⟩
  have hle : (principalDivisorOfFunction k x)⁻ ≤ D := by
    rw [negPart_def]
    refine sup_le ?_ hD
    rw [← sub_nonneg, sub_neg_eq_add]
    simpa [add_comm] using (mem_riemann_roch_iff_effective hx0).1 hm
  have hdeg : (principalDivisorOfFunction k x)⁻.degree ≤ D.degree := by
    have := DivisorTheory.degree_nonneg2 (sub_nonneg.2 hle)
    rw [map_sub] at this
    omega
  have a := degree_pole_divisor_eq_finrank hxk
  have b := degree_pole_divisor_eq_finrank hx
  omega

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
