/- Reading edition
Uses divisor pushforwards and ramification to choose a natural number ℓ for which every
nonzero polynomial denominator of Norm(ℓ + ∂s) has degree greater than twice the covering
degree.
-/

import P.ExplicitBounds.F.FunctionFieldModelReductionStatements
import P.ExplicitBounds.C.CanonicalAndPluricanonicalDimensions
import P.ExplicitBounds.F.FiberwiseIntegralityAndRamification
import P.ExplicitBounds.P.PlacesOfTheRationalSubfield
import P.ExplicitBounds.D.DifferentialDivisorsAndLocalOrders

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D
open coordinateData.V ArithBounds.FunctionFields2

private theorem push_eq_sum_over_fiber {K Ω : Type} [Field K] [Algebra AlgNumbers K] [hasGraphSizeBound AlgNumbers K] [Field Ω] [Algebra AlgNumbers Ω]
    [hasGraphSizeBound AlgNumbers Ω] (m : FunctionFieldMorphism AlgNumbers K AlgNumbers Ω) (D : Divisor3 AlgNumbers Ω) (P : Place2 AlgNumbers K) :
    m.push D P = ∑ Q ∈ (m.finite_preimage P).toFinset, D Q := by
  classical
  rw [FunctionFieldMorphism.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

private theorem sum_root_exponents_le_natDegree (S : Finset AlgNumbers) (k : AlgNumbers → ℕ) {p : AlgNumbers[X]} (hp : p ≠ 0)
    (h : ∀ b ∈ S, (X - C b) ^ k b ∣ p) : ∑ b ∈ S, k b ≤ p.natDegree := by
  have hd : ∏ b ∈ S, (X - C b) ^ k b ∣ p :=
    Finset.prod_dvd_of_coprime (fun b _ b' _ hNe =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id hNe).pow) h
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _] at this
  simpa using this

theorem exists_shift_large_norm_denominator : shiftedNormDenominatorBound := by
  intro Ω _ _ fieldData g s S hg hgen hSimplePolesAtInfinity hAdaptedGenerator hS
  have : hasGraphSizeBound AlgNumbers Ω := ⟨⟨fieldData.t, fieldData.transcendental, fieldData.finite⟩⟩
  have := fieldData.finite
  set t := fieldData.t with htDef
  have hsep : isSeparatingParameter AlgNumbers t := ⟨fieldData.transcendental, inferInstance⟩
  have htne : ∀ b : AlgNumbers, t - algebraMap AlgNumbers Ω b ≠ 0 := fun b h => fieldData.transcendental (by
    rw [show fieldData.t = algebraMap AlgNumbers Ω b from sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap b)
  have hgg : g = genus2 AlgNumbers Ω := by
    obtain ⟨N, hN⟩ := hgen
    refine Genus2.eq ⟨N, fun D hD => ?_⟩
    refine Eq.trans ?_ (hN D hD)
    congr 2
    exact congrArg (fun M : Submodule AlgNumbers Ω => finrank AlgNumbers M) (Submodule.span_eq (combinedStageValue D)).symm
  have hn2 : 2 ≤ fieldData.degree3 := by
    have hpos : 0 < fieldData.degree3 := Module.finrank_pos
    by_contra hlt
    have htop : AlgNumbers⟮t⟯ = ⊤ := by
      have hb : (⊤ : IntermediateField AlgNumbers⟮t⟯ Ω) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 (by
          rw [IntermediateField.finrank_top']
          change fieldData.degree3 = 1
          omega)
      refine eq_top_iff.2 fun y _ => ?_
      have hy : y ∈ (⊥ : IntermediateField AlgNumbers⟮t⟯ Ω) := hb ▸ IntermediateField.mem_top
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact a.2
    have := genus_eq_zero_of_adjoin_eq_top htop
    omega
  set R : Divisor3 AlgNumbers Ω := differentialDivisor AlgNumbers t + (2 : ℤ) • (coordWeight AlgNumbers t)⁻ with hR
  have hRZeroOfOrderNeg : ∀ Q : Place2 AlgNumbers Ω, Q.ord2 t < 0 → R Q = 0 := by
    intro Q hQ
    have h1 : 1 < Q.1 t := not_le.1 fun h => (not_le.2 hQ) ((Q.order_nonneg_iff_valuation_le_one2 t).2 h)
    have h2 : Q.ord2 t = -1 := by
      rw [Place2.ord2, hSimplePolesAtInfinity Q h1, WithZero.log_exp]
    have hDistanceAux : t ≠ 0 := fun e => by simp [e, Place2.ord2] at h2
    obtain ⟨-, h3⟩ := deriv_order_eq_order_sub_one Q hDistanceAux (by rw [h2]; norm_num)
    rw [hR, Finsupp.add_apply, Finsupp.smul_apply, differential_divisor_apply hsep, differentialOrder, h3,
      show (coordWeight AlgNumbers t)⁻ Q = (coordWeight AlgNumbers t Q)⁻ from rfl, principal_divisor_apply, h2]
    simp
  have hRamificationCoeffAtFinitePlace : ∀ (Q : Place2 AlgNumbers Ω) (b : AlgNumbers), 0 < Q.ord2 (t - algebraMap AlgNumbers Ω b) →
      R Q = Q.ord2 (t - algebraMap AlgNumbers Ω b) - 1 := by
    intro Q b hQ
    have hOrderTNonneg : 0 ≤ Q.ord2 t := by
      rw [Place2.order_nonneg_iff_valuation_le_one2]
      have := ((Q.order_pos_iff_valuation_lt_one (htne b)).1 hQ).le
      rw [← sub_add_cancel t (algebraMap AlgNumbers Ω b)]
      exact Q.1.map_add_le this (valuation_constant_le_one Q b)
    obtain ⟨-, h3⟩ := deriv_order_eq_order_sub_one Q (htne b) (Int.cast_ne_zero.2 hQ.ne')
    have hd : dualDerivation AlgNumbers Q.u (t - algebraMap AlgNumbers Ω b) = dualDerivation AlgNumbers Q.u t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hR, Finsupp.add_apply, Finsupp.smul_apply, differential_divisor_apply hsep, differentialOrder, ← hd, h3,
      show (coordWeight AlgNumbers t)⁻ Q = (coordWeight AlgNumbers t Q)⁻ from rfl, principal_divisor_apply, negPart_eq_zero.2 hOrderTNonneg]
    simp
  have hDegreeR : R.degree = 2 * (g : ℤ) - 2 + 2 * fieldData.degree3 := by
    rw [hR, map_add, map_zsmul, (canonical_degree_and_dimension hsep).1, degree_pole_divisor_eq_finrank fieldData.transcendental, hgg,
      smul_eq_mul]
    rfl
  have hfin : ∀ Q : Place2 AlgNumbers Ω, 0 ≤ Q.ord2 t → 0 < Q.ord2 (t - algebraMap AlgNumbers Ω (Q.ev t)) := fun Q hQ =>
    (Q.order_pos_iff_valuation_lt_one (htne _)).2 (Q.valuation_sub_ev_lt_one ((Q.order_nonneg_iff_valuation_le_one2 t).1 hQ))
  have hDerivativePoleAtRamification : ∀ (Q : Place2 AlgNumbers Ω) (b : AlgNumbers), 2 ≤ Q.ord2 (t - algebraMap AlgNumbers Ω b) →
      b ∈ S ∧ Q.1 (fieldData.d s) = exp (Q.ord2 (t - algebraMap AlgNumbers Ω b) - 1) := by
    intro Q b hQ
    have hOver : fieldData.Over Q b (Q.ord2 (t - algebraMap AlgNumbers Ω b)).toNat := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Q.v_eq_sum_V (htne b)]
    have h2 : 2 ≤ (Q.ord2 (t - algebraMap AlgNumbers Ω b)).toNat := by omega
    refine ⟨hS Q b _ hOver h2, ?_⟩
    have hDerivativeValuation := hAdaptedGenerator.2.2 Q b _ hOver h2
    rwa [Int.toNat_of_nonneg (by omega)] at hDerivativeValuation
  classical
  let T : AlgNumbers → Finset (Place2 AlgNumbers Ω) := fun b => (coordWeight AlgNumbers (t - algebraMap AlgNumbers Ω b))⁺.support
  have hT : ∀ b Q, Q ∈ T b ↔ 0 < Q.ord2 (t - algebraMap AlgNumbers Ω b) := by
    intro b Q
    simp only [T, Finsupp.mem_support_iff,
      show ∀ f : Divisor3 AlgNumbers Ω, f⁺ Q = (f Q)⁺ from fun _ => rfl, principal_divisor_apply]
    rw [Ne, posPart_eq_zero, not_le]
  have hTcard : ∀ b, (T b).card ≤ fieldData.degree3 := by
    intro b
    have hSubTranscendental : Transcendental AlgNumbers (t - algebraMap AlgNumbers Ω b) := fun h =>
      fieldData.transcendental (by simpa using h.add (isAlgebraic_algebraMap (R := AlgNumbers) (A := Ω) b))
    have hadj : AlgNumbers⟮t - algebraMap AlgNumbers Ω b⟯ = AlgNumbers⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
      (IntermediateField.adjoin_simple_le_iff.2 (by
        simpa using add_mem (mem_adjoin_simple_self AlgNumbers (t - algebraMap AlgNumbers Ω b))
          (IntermediateField.algebraMap_mem AlgNumbers⟮t - algebraMap AlgNumbers Ω b⟯ b)))
    have hDegreeAux := degree_zero_divisor_eq_finrank hSubTranscendental
    rw [hadj, Finsupp.degree_apply] at hDegreeAux
    have h1 : (T b).card • (1 : ℤ) ≤ ∑ Q ∈ T b, (coordWeight AlgNumbers (t - algebraMap AlgNumbers Ω b))⁺ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (coordWeight AlgNumbers (t - algebraMap AlgNumbers Ω b))⁺ Q := posPart_nonneg (coordWeight AlgNumbers _ Q)
        omega
    have h2 : ((T b).card : ℤ) ≤ finrank AlgNumbers⟮t⟯ Ω := by
      simpa using h1.trans hDegreeAux.le
    exact_mod_cast h2
  let excludedValues : Finset AlgNumbers := S.biUnion fun b => (T b).image fun Q => -Q.ev (fieldData.d s)
  have hExcludedCard : excludedValues.card ≤ S.card * fieldData.degree3 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ fieldData.degree3 fun b _ =>
      Finset.card_image_le.trans (hTcard b)).trans ?_)
    simp
  obtain ⟨l', hLMem, hLNotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := excludedValues) (t := (Finset.range (S.card * fieldData.degree3 + 1)).image (Nat.cast : ℕ → AlgNumbers)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hLMem
  refine ⟨hn2, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  set x : Ω := (l : Ω) + fieldData.d s with hx
  have hShiftAvoidsFiberZeros : ∀ b ∈ S, ∀ Q : Place2 AlgNumbers Ω, 0 < Q.ord2 (t - algebraMap AlgNumbers Ω b) → ¬ Q.1 x < 1 := by
    intro b hb Q hQ hlt
    apply hLNotMem
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨Q, (hT b Q).2 hQ, ?_⟩⟩
    have : Q.ev (fieldData.d s) = -(l : AlgNumbers) := Place2.ev_eq_of_residue Q (by
      convert hlt using 2
      rw [map_neg, map_natCast, hx]
      ring)
    rw [this, neg_neg]
  have hShiftPreservesRamifiedPole : ∀ (Q : Place2 AlgNumbers Ω) (b : AlgNumbers), 2 ≤ Q.ord2 (t - algebraMap AlgNumbers Ω b) →
      b ∈ S ∧ x ≠ 0 ∧ Q.ord2 x = -(Q.ord2 (t - algebraMap AlgNumbers Ω b) - 1) := by
    intro Q b hQ
    obtain ⟨hb, hDerivativeValuation⟩ := hDerivativePoleAtRamification Q b hQ
    have hv1 : 1 < Q.1 (fieldData.d s) := by
      rw [hDerivativeValuation, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlv : Q.1 (l : Ω) ≤ 1 := by simpa using valuation_constant_le_one Q (l : AlgNumbers)
    have hxv : Q.1 x = Q.1 (fieldData.d s) := Q.1.map_add_eq_of_lt_right (hlv.trans_lt hv1)
    refine ⟨hb, fun h => ?_, by rw [Place2.ord2, hxv, hDerivativeValuation, WithZero.log_exp]⟩
    rw [h, map_zero] at hxv
    exact (zero_lt_one.trans hv1).ne hxv
  intro A B hB hAB
  have := simple_subfield_is_function_field hsep
  set m := simpleSubfieldInclusion (k := AlgNumbers) t with hm
  set y := AdjoinSimple.gen AlgNumbers t with hy
  have hex : ∀ b : AlgNumbers, ∃ P : Place2 AlgNumbers AlgNumbers⟮t⟯, P.ord2 (y - algebraMap AlgNumbers AlgNumbers⟮t⟯ b) = 1 := fun b => by
    obtain ⟨P, ⟨-, hP⟩, -⟩ := exists_unique_generator_sub_const_zero hsep b
    exact ⟨P, hP⟩
  choose P' hP' using hex
  have hYSubNeZero : ∀ b, y - algebraMap AlgNumbers AlgNumbers⟮t⟯ b ≠ 0 := fun b h => by
    have := hP' b
    rw [h] at this
    simp [Place2.ord2] at this
  have hyv : ∀ b, (P' b).1 (y - algebraMap AlgNumbers AlgNumbers⟮t⟯ b) = exp (-1) := fun b => by
    rw [(P' b).v_eq_sum_V (hYSubNeZero b), hP' b]
  have hylt : ∀ b, (P' b).1 (y - algebraMap AlgNumbers AlgNumbers⟮t⟯ b) < 1 := fun b =>
    ((P' b).order_pos_iff_valuation_lt_one (hYSubNeZero b)).1 (by rw [hP' b]; norm_num)
  have hFiberMemIff : ∀ b (Q : Place2 AlgNumbers Ω), Q ∈ (m.finite_preimage (P' b)).toFinset ↔
      0 < Q.ord2 (t - algebraMap AlgNumbers Ω b) := fun b Q =>
    (Set.Finite.mem_toFinset _).trans
      (generator_sub_const_zero_fiber_order hsep b Q (P' b) (by rw [hP' b]; norm_num))
  have hPushNonneg : ∀ b, 0 ≤ m.push R (P' b) := fun b => by
    rw [push_eq_sum_over_fiber]
    refine Finset.sum_nonneg fun Q hQ => ?_
    have := (hFiberMemIff b Q).1 hQ
    rw [hRamificationCoeffAtFinitePlace Q b this]
    omega
  have hNormOrderLeNegRamification : ∀ b ∈ S, (P' b).ord2 (m.digitIndex x) ≤ -m.push R (P' b) := by
    intro b hb
    rw [order_norm_eq_sum_fiber, push_eq_sum_over_fiber, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hQ' := (hFiberMemIff b Q).1 hQ
    rw [hRamificationCoeffAtFinitePlace Q b hQ']
    rcases lt_or_ge 1 (Q.ord2 (t - algebraMap AlgNumbers Ω b)) with h | h
    · exact ((hShiftPreservesRamifiedPole Q b h).2.2).le
    · have hx0 : x ≠ 0 := fun h0 => hShiftAvoidsFiberZeros b hb Q hQ' (by rw [h0, map_zero]; exact zero_lt_one)
      have : ¬ 0 < Q.ord2 x := fun hpos => hShiftAvoidsFiberZeros b hb Q hQ' ((Q.order_pos_iff_valuation_lt_one hx0).1 hpos)
      omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < R.degree := by rw [hDegreeR]; omega
    rw [Finsupp.degree_apply] at hpos
    obtain ⟨Q, -, hQ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ Q ∈ R.support, (0 : ℤ) < ∑ Q ∈ R.support, R Q)
    have hDistanceAux : 0 ≤ Q.ord2 t := by
      by_contra h
      rw [hRZeroOfOrderNeg Q (not_le.1 h)] at hQ
      exact lt_irrefl _ hQ
    have := hRamificationCoeffAtFinitePlace Q (Q.ev t) (hfin Q hDistanceAux)
    exact (hShiftPreservesRamifiedPole Q (Q.ev t) (by omega)).2.1
  have hAB' : m.digitIndex x * aeval y B = aeval y A := by
    apply (algebraMap AlgNumbers⟮t⟯ Ω).injective
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, hy,
      AdjoinSimple.algebraMap_gen]
    exact hAB
  have hNormXNeZero : m.digitIndex x ≠ 0 := norm_ne_zero m hx0
  have hB0 : aeval y B ≠ 0 := fun h => hB ((transcendental_iff.1 (adjoin_simple_gen_is_separating hsep).1) B h)
  have hdvd : ∀ b ∈ S, (X - C b) ^ (m.push R (P' b)).toNat ∣ B := by
    intro b hb
    refine linear_pow_dvd_of_valuation_bound (hyv b) hB ?_
    have hValYLeOne : (P' b).1 y ≤ 1 := by
      rw [← sub_add_cancel y (algebraMap AlgNumbers AlgNumbers⟮t⟯ b)]
      exact (P' b).1.map_add_le (hylt b).le (valuation_constant_le_one _ b)
    have hA : 0 ≤ (P' b).ord2 (aeval y A) := ((P' b).order_nonneg_iff_valuation_le_one2 _).2 (valuation_aeval_le_one4 _ hValYLeOne A)
    have hAevalANeZero : aeval y A ≠ 0 := hAB' ▸ mul_ne_zero hNormXNeZero hB0
    have hmul := (P' b).order_mul3 hNormXNeZero hB0
    rw [hAB'] at hmul
    have := hNormOrderLeNegRamification b hb
    rw [(P' b).v_eq_sum_V hB0, WithZero.exp_le_exp, Int.toNat_of_nonneg (hPushNonneg b)]
    omega
  have hinj : Set.InjOn P' S := by
    intro b₁ _ b₂ _ h
    have e₁ : (P' b₁).ev y = b₁ := Place2.ev_eq_of_residue _ (hylt b₁)
    have e₂ : (P' b₂).ev y = b₂ := Place2.ev_eq_of_residue _ (hylt b₂)
    rw [← e₁, ← e₂, h]
  have hsupp : (m.push R).support ⊆ S.image P' := by
    intro P hP
    rw [Finsupp.mem_support_iff, push_eq_sum_over_fiber] at hP
    obtain ⟨Q, hQ, hSummandNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have hDistanceAux : 0 ≤ Q.ord2 t := by
      by_contra h
      exact hSummandNeZero (hRZeroOfOrderNeg Q (not_le.1 h))
    have h1 := hfin Q hDistanceAux
    have h2 := hRamificationCoeffAtFinitePlace Q _ h1
    have h3 : 2 ≤ Q.ord2 (t - algebraMap AlgNumbers Ω (Q.ev t)) := by omega
    have hres := (Set.Finite.mem_toFinset _).1 hQ
    refine Finset.mem_image.2 ⟨Q.ev t, (hShiftPreservesRamifiedPole Q _ h3).1, ?_⟩
    rw [← hres]
    exact ((generator_sub_const_zero_fiber_order hsep (Q.ev t) Q (P' (Q.ev t)) (by rw [hP' _]; norm_num)).2 h1).symm
  have hsum : (m.push R).degree = ∑ b ∈ S, m.push R (P' b) := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp fun P _ hP => Finsupp.notMem_support_iff.1 hP,
      Finset.sum_image hinj]
  have hle := sum_root_exponents_le_natDegree S (fun b => (m.push R (P' b)).toNat) hB hdvd
  have hcast : ∑ b ∈ S, ((m.push R (P' b)).toNat : ℤ) ≤ B.natDegree := by exact_mod_cast hle
  rw [Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (hPushNonneg b), ← hsum, FunctionFieldMorphism.degree_push,
    hDegreeR] at hcast
  omega

end ArithBounds.FunctionFieldReduction
