/- Reading edition
Shows derivations preserving the valuation ring descend to reductions, and deduces in
characteristic zero that good reduction parameters yield separating reduction structures.
-/

module
public import P.Arithmetic.D.DerivationsPreservingValuationRings
public import P.Arithmetic.D.DescentAndUnitNormalization
public import P.Arithmetic.D.DivisorSpecializationAndReduction
public import P.AdditionalResults.N.NormalizedDerivationsAndSeparation

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]

omit [IsAlgClosed k] [IsAlgClosed residueField6] in
private theorem IsGoodReductionParameter.deriv_lt_one_of_lt_one {t : L} (ht : R.IsGoodReductionParameter t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f : L} (hWitness : R.valuation4 f < 1) : R.valuation4 (d f) < 1 := by
  rcases eq_or_ne f 0 with rfl | hfNe15
  · simp
  obtain ⟨c, hc⟩ := ht.exists_scalar_unit_valuation hfNe15
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcf : c • f ∈ R.W := mem_iff_valuation_le_one.2 hc.le
  have e : f = c⁻¹ • (c • f) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hvc : R.valuation4 (algebraMap k L c⁻¹) = R.valuation4 f := by
    have h := congrArg R.valuation4 e
    rw [Algebra.smul_def c⁻¹, map_mul, hc, mul_one] at h
    exact h.symm
  have hDf2 : d f = c⁻¹ • d (c • f) := by rw [← d.map_smul, ← e]
  rw [hDf2, Algebra.smul_def, map_mul, hvc]
  calc R.valuation4 f * R.valuation4 (d (c • f)) ≤ R.valuation4 f * 1 :=
        mul_le_mul_of_nonneg_left (mem_iff_valuation_le_one.1 (hd _ hcf)) zero_le
    _ < 1 := by rwa [mul_one]

omit [IsAlgClosed k] [IsAlgClosed residueField6] in
private theorem IsGoodReductionParameter.reduce_deriv_congr {t : L} (ht : R.IsGoodReductionParameter t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) (hfg : R.residueMap8 f = R.residueMap8 g) :
    R.residueMap8 (d f) = R.residueMap8 (d g) := by
  have hWitness : R.valuation4 (f - g) < 1 :=
    (reduce_eq_zero_iff_valuation_lt_one2 (sub_mem hf hg)).1 (by rw [reduce_sub hf hg, hfg, sub_self])
  have h := ht.deriv_lt_one_of_lt_one d hd hWitness
  rw [map_sub] at h
  have h0 := (reduce_eq_zero_iff_valuation_lt_one2 (sub_mem (hd f hf) (hd g hg))).2 h
  rwa [reduce_sub (hd f hf) (hd g hg), sub_eq_zero] at h0

omit [IsAlgClosed k] [IsAlgClosed residueField6] in
theorem IsGoodReductionParameter.exists_reduced_derivation {t : L} (ht : R.IsGoodReductionParameter t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) :
    ∃ hDistBound5 : Derivation residueField6 boundedField boundedField, ∀ f ∈ R.W, R.residueMap8 (d f) = hDistBound5 (R.residueMap8 f) := by
  choose lift hLiftMem2 hlift using R.reduce_surjective
  have hφ : ∀ f ∈ R.W, R.residueMap8 (d (lift (R.residueMap8 f))) = R.residueMap8 (d f) :=
    fun f hf => ht.reduce_deriv_congr d hd (hLiftMem2 _) hf (hlift _)
  let φ : boundedField →ₗ[residueField6] boundedField :=
    { toFun := fun b => R.residueMap8 (d (lift b))
      map_add' := fun b c => by
        have e : b + c = R.residueMap8 (lift b + lift c) := by
          rw [reduce_add2 (hLiftMem2 b) (hLiftMem2 c), hlift, hlift]
        rw [e, hφ _ (add_mem (hLiftMem2 b) (hLiftMem2 c)), map_add,
          reduce_add2 (hd _ (hLiftMem2 b)) (hd _ (hLiftMem2 c))]
      map_smul' := fun a b => by
        obtain ⟨α, hα, rfl⟩ := R.reduceBase_surjective a
        have hs := smul_mem_and_reduce_smul hα (hLiftMem2 b)
        have e : R.reduceBase α • b = R.residueMap8 (α • lift b) := by rw [hs.2, hlift]
        rw [RingHom.id_apply, e, hφ _ hs.1, d.map_smul, (smul_mem_and_reduce_smul hα (hd _ (hLiftMem2 b))).2] }
  refine ⟨Derivation.mk' φ fun b c => ?_, fun f hf => ?_⟩
  · have e : b * c = R.residueMap8 (lift b * lift c) := by
      rw [reduce_mul3 (hLiftMem2 b) (hLiftMem2 c), hlift, hlift]
    have hb := hd _ (hLiftMem2 b)
    have hc := hd _ (hLiftMem2 c)
    show R.residueMap8 (d (lift (b * c))) = b • R.residueMap8 (d (lift c)) + c • R.residueMap8 (d (lift b))
    rw [e, hφ _ (mul_mem (hLiftMem2 b) (hLiftMem2 c)), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      reduce_add2 (mul_mem (hLiftMem2 b) hc) (mul_mem (hLiftMem2 c) hb), reduce_mul3 (hLiftMem2 b) hc,
      reduce_mul3 (hLiftMem2 c) hb, hlift, hlift, smul_eq_mul, smul_eq_mul]
  · exact (hφ f hf).symm

theorem IsGoodReductionParameter.isSeparatingReduction_of_good {x : L} (hx : R.IsGoodReductionParameter x) (hs : IsSeparatingElement k x)
    (hs' : IsSeparatingElement residueField6 (R.residueMap8 x)) : R.IsSeparatingReduction x := by
  obtain ⟨y, hy, hfr⟩ := hx.exists_power_frame_of_separating hs'
  have hmem : ∀ f ∈ R.W, derivativeWrt k x f ∈ R.W := fun f hf =>
    hfr.deriv_mem_of_power_frame hy hs' (derivativeWrt k x) (by rw [derivative_self hs]; exact one_mem _) hf
  obtain ⟨hDistBound5, hdb⟩ := hx.exists_reduced_derivation (derivativeWrt k x) hmem
  have h1 : hDistBound5 (R.residueMap8 x) = 1 := by rw [← hdb x hx.mem, derivative_self hs, reduce_one2]
  refine ⟨hx.mem, hs, hs', hmem, fun f hf => ?_⟩
  rw [hdb f hf, derivation_eq_smul_derivative hs' hDistBound5, Derivation.smul_apply, h1, one_smul]

private theorem degree_le_of_le {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) : D.degree ≤ E.degree := by
  have h0 : 0 ≤ (E - D).degree := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_nonneg fun P _ => sub_nonneg.2 (h P)
  rw [map_sub] at h0
  linarith

theorem IsGoodReduction.exists_good_param_separating (h : R.IsGoodReduction) :
    ∃ x, R.IsGoodReductionParameter x ∧ IsSeparatingElement residueField6 (R.residueMap8 x) := by
  classical
  obtain ⟨t, ht⟩ := h.exists_base_element
  obtain ⟨Q, hQ⟩ := exists_place_valuation_sub_constant_lt_one ht.transcendental (0 : residueField6)
  have hQLe2 : Q.1 (R.residueMap8 t) ≤ 1 := by simpa using hQ.le
  obtain ⟨m₀, hm₀⟩ := eventually_exists_simple_zero_section ht.transcendental hQLe2
  obtain ⟨m₁, hm₁⟩ := ht.exists_lift_riemannRoch h.genusEq
  set m := max m₀ m₁
  obtain ⟨b, hbL, hNonneg6, hqAux5, hUniform⟩ := hm₀ m (le_max_left _ _) (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻.support
  obtain ⟨a, hLimitEq, haCondition, hab⟩ := hm₁ m (le_max_right _ _) b hbL
  have hBTrans : Transcendental residueField6 b := by
    rw [transcendental_iff_not_constant]
    rintro ⟨c, rfl⟩
    rw [Place2.order_algebraMap] at hqAux5
    exact zero_ne_one hqAux5
  have hle : m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻ ≤ (principalDivisorOfFunction residueField6 b)⁻ := by
    intro P
    by_cases hP : P ∈ (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻.support
    · have hPQ : P ≠ Q := by
        rintro rfl
        exact (Finsupp.mem_support_iff.1 hP) ((pole_divisor_eq_zero_iff).2 hQLe2)
      have hValEq := hUniform P hP hPQ
      rw [← principal_divisor_apply] at hValEq
      rw [negPart_def (principalDivisorOfFunction residueField6 b), Finsupp.sup_apply, Finsupp.neg_apply, hValEq, neg_neg]
      exact le_sup_left
    · rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 hP, smul_zero]
      exact (negPart_nonneg (principalDivisorOfFunction residueField6 b)) P
  refine ⟨a, good_parameter_of_pole_degree_le (hab ▸ hBTrans) (nsmul_nonneg (negPart_nonneg _) m) hLimitEq ?_, ?_⟩
  · rw [hab, map_nsmul, ← ht.pole_degree_eq, ← map_nsmul]
    exact degree_le_of_le hle
  · rw [hab]
    exact ⟨hBTrans, separable_of_order_eq_one Q hqAux5⟩

theorem IsGoodReduction.exists_separating_reduction [CharZero k] (h : R.IsGoodReduction) : ∃ x, R.IsSeparatingReduction x := by
  obtain ⟨x, hx, hs'⟩ := h.exists_good_param_separating
  have hStepError := transcendental_of_residue_transcendental hx.transcendental
  have := finite_dimensional_over_parameter hStepError
  exact ⟨x, hx.isSeparatingReduction_of_good ⟨hStepError, inferInstance⟩ hs'⟩

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
