/- Reading edition
Sets up a separating function with prescribed divisor and branch behaviour, then derives
nonvanishing of the derivative, membership of a constructed section in a pluricanonical
space, and pole degree bounds.
-/

module
public import P.Arithmetic.C.ChartSystemWeightedQuotients
public import P.Arithmetic.P.PolynomialCoversAndCriticalValues
public import P.AdditionalResults.C.CanonicalDifferentialDimensions

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K]

structure IsBranchedProjectionData (ξ s : K) (π : k[X]) (d : ℕ) {r : ℕ} (a : Fin r → k) : Prop where
  two_le_genus : 2 ≤ genus2 k K
  is_separating_parameter2 : IsSeparatingElement k ξ
  ne_zero : s ≠ 0
  chart_x_pole_divisor_eq : (principalDivisorOfFunction k ξ)⁻ = principalDivisorOfFunction k s + ((4 : ℕ) : ℤ) • differentialDivisor k ξ
  degreeEq2 : ∀ P : Place2 k K, -1 ≤ P.ord2 ξ
  monic : π.Monic
  natDegree_eq : π.natDegree = d
  pos : 0 < d
  injective : Function.Injective a
  branch : ∀ P : Place2 k K, P.1 ξ ≤ 1 → (∀ i, P.ev (aeval ξ π) ≠ a i) →
    P.ord2 (aeval ξ π - algebraMap k K (P.ev (aeval ξ π))) = 1

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem valuation_prod_eq_sum (P : Place2 k K) {ι : Type} (u : Finset ι) (f : ι → K) :
    (∀ i ∈ u, f i ≠ 0) → P.ord2 (∏ i ∈ u, f i) = ∑ i ∈ u, P.ord2 (f i) := by
  classical
  refine Finset.induction_on u (fun _ => by simp [Place2.ord2]) ?_
  intro j u hj ih hf
  have hj0 := hf j (Finset.mem_insert_self j u)
  have hu : ∀ i ∈ u, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
  rw [Finset.prod_insert hj, Finset.sum_insert hj, P.order_mul3 hj0 (Finset.prod_ne_zero_iff.2 hu), ih hu]

private theorem negPart_divisor_apply (f : K) (P : Place2 k K) : (principalDivisorOfFunction k f)⁻ P = max (-P.ord2 f) 0 := by
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, principal_divisor_apply]

private theorem posPart_divisor_apply (f : K) (P : Place2 k K) : (principalDivisorOfFunction k f)⁺ P = max (P.ord2 f) 0 := by
  simp only [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply, principal_divisor_apply]

omit [hasGraphSizeBound k K] in
private theorem transcendental_sub_algebraMap3 {t : K} (ht : Transcendental k t) (b : k) :
    Transcendental k (t - algebraMap k K b) := by
  rw [transcendental_iff_not_constant] at ht ⊢
  rintro ⟨c, hc⟩
  exact ht ⟨c + b, by rw [map_add, hc, sub_add_cancel]⟩

private theorem valuation_aeval_sub_of_pole {x : K} {π : k[X]}
    (hπ : 0 < π.natDegree) (P : Place2 k K) (hP : P.ord2 x = -1) (b : k) :
    P.ord2 (aeval x π - algebraMap k K b) = -π.natDegree := by
  have e := congrArg (fun D : Divisor3 k K => D P) (pole_divisor_aeval (π := π - C b) x (by rwa [natDegree_sub_C]))
  simp only [negPart_divisor_apply, Finsupp.smul_apply, smul_eq_mul, map_sub, aeval_C, natDegree_sub_C, hP] at e
  have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
  rw [neg_neg, max_eq_left zero_le_one, mul_one] at e
  omega

variable [CharZero k] {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem IsBranchedProjectionData.aeval_derivative_ne_zero2 (h : IsBranchedProjectionData ξ s π d a) : aeval ξ (derivative π) ≠ 0 := by
  have hd : derivative π ≠ 0 := fun e => by
    have := Polynomial.derivative_eq_zero.1 e
    have := h.pos
    rw [h.natDegree_eq] at *
    omega
  exact fun e => h.is_separating_parameter2.1 ⟨_, hd, e⟩

theorem IsBranchedProjectionData.section_ne_zero_mem_pluricanonical (h : IsBranchedProjectionData ξ s π d a) (hm : r * d ≤ m) (hw : w + 1 = 4 * m)
    (hη : η * aeval ξ (derivative π) = (∏ i, (aeval ξ π - algebraMap k K (a i))) * s ^ m) :
    η ≠ 0 ∧ η ∈ pluricanonicalSpace k ξ w ∧ ∀ (P : Place2 k K) (i : Fin r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
      P.ord2 η + w * differentialDivisor k ξ P = 1 := by
  have hξ := h.is_separating_parameter2
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  set t := aeval ξ π with htDef
  have hTrans12 : Transcendental k t := (transcendental_aeval_and_finrank hξ.1 hπ).1
  have hdt : derivativeWrt k ξ t = aeval ξ (derivative π) := by
    rw [htDef, Derivation.map_aeval, derivative_self hξ, smul_eq_mul, mul_one]
  have htSpec : IsSeparatingElement k t := (isSeparating_iff_derivative_ne_zero hξ).2 (hdt ▸ h.aeval_derivative_ne_zero2)
  have hsub : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    transcendental_iff_not_constant.1 hTrans12 ⟨c, (sub_eq_zero.1 e).symm⟩
  have hProdBound : ∏ i, (t - algebraMap k K (a i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hsub _
  have hEtaNeZero : η ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hη
    exact mul_ne_zero hProdBound (pow_ne_zero _ h.ne_zero) hη.symm
  have key : ∀ P : Place2 k K, P.ord2 η + w * differentialDivisor k ξ P =
      ∑ i, P.ord2 (t - algebraMap k K (a i)) + m * max (-P.ord2 ξ) 0 - differentialOrder k t P := by
    intro P
    have e1 := congrArg P.ord2 hη
    rw [P.order_mul3 hEtaNeZero h.aeval_derivative_ne_zero2, P.order_mul3 hProdBound (pow_ne_zero _ h.ne_zero),
      valuation_prod_eq_sum P _ _ fun i _ => hsub _, ← zpow_natCast, P.order_zpow2] at e1
    have e2 := congrArg (fun D : Divisor3 k K => D P) (differentialDivisor_change hξ htSpec)
    simp only [Finsupp.add_apply, principal_divisor_apply, differentialDivisor_apply htSpec, hdt] at e2
    have e3 := congrArg (fun D : Divisor3 k K => D P) h.chart_x_pole_divisor_eq
    simp only [negPart_divisor_apply, Finsupp.add_apply, Finsupp.smul_apply, principal_divisor_apply, smul_eq_mul] at e3
    have hw' : (w : ℤ) + 1 = 4 * m := by exact_mod_cast hw
    linear_combination e1 + e2 - (m : ℤ) * e3 + differentialDivisor k ξ P * hw'
  have main : ∀ P : Place2 k K, 0 ≤ P.ord2 η + w * differentialDivisor k ξ P ∧
      ∀ i, P.1 (t - algebraMap k K (a i)) < 1 → P.ord2 η + w * differentialDivisor k ξ P = 1 := by
    intro P
    rw [key P]
    rcases le_or_gt (P.1 ξ) 1 with hx1 | hx1
    · have hN : max (-P.ord2 ξ) 0 = 0 := by
        have := (P.order_nonneg_iff_valuation_le_one2 ξ).2 hx1
        omega
      have htLower : P.1 t ≤ 1 := valuation_aeval_le_one4 P hx1 π
      set c := P.ev t with hcDef
      have hc := P.valuation_sub_ev_lt_one htLower
      have he := (P.order_pos_iff_valuation_lt_one (hsub c)).2 hc
      have hD : differentialOrder k t P = P.ord2 (t - algebraMap k K c) - 1 := by
        have := (valuation_derivative_eq_sub_one P (hsub c) (by exact_mod_cast he.ne')).2
        rwa [map_sub, Derivation.map_algebraMap, sub_zero] at this
      have hreg : ∀ i, 0 ≤ P.ord2 (t - algebraMap k K (a i)) := fun i =>
        (P.order_nonneg_iff_valuation_le_one2 _).2 ((P.1.map_sub _ _).trans (max_le htLower (valuation_constant_le_one P _)))
      have hat : ∀ j, c = a j →
          ∑ i, P.ord2 (t - algebraMap k K (a i)) = P.ord2 (t - algebraMap k K c) := by
        intro j hj
        rw [Finset.sum_eq_single j, hj]
        · intro i _ hij
          have hNonzero : a j - a i ≠ 0 := sub_ne_zero.2 fun e => hij (h.injective e).symm
          have e : t - algebraMap k K (a i) = algebraMap k K (a j - a i) + (t - algebraMap k K c) := by
            rw [hj, map_sub]
            ring
          have hWitness : P.1 (t - algebraMap k K (a i)) = 1 := by
            rw [e, P.1.map_add_eq_of_lt_left (by rw [P.2.2 _ hNonzero]; exact hc), P.2.2 _ hNonzero]
          simp [Place2.ord2, hWitness]
        · simp
      refine ⟨?_, fun i hi => ?_⟩
      · by_cases hc' : ∃ j, c = a j
        · obtain ⟨j, hj⟩ := hc'
          rw [hat j hj, hN, hD]
          omega
        · simp only [not_exists] at hc'
          have h1 := h.branch P hx1 hc'
          rw [hD, h1, hN]
          simpa using Finset.sum_nonneg fun i _ => hreg i
      · rw [hat i (P.ev_eq_of_residue hi), hN, hD]
        omega
    · have hneg : P.ord2 ξ < 0 := by
        by_contra hc
        exact (not_le.2 hx1) ((P.order_nonneg_iff_valuation_le_one2 ξ).1 (not_lt.1 hc))
      have hx := h.degreeEq2 P
      have hxe : P.ord2 ξ = -1 := by omega
      have hp : ∀ b : k, P.ord2 (t - algebraMap k K b) = -d := fun b => by
        rw [valuation_aeval_sub_of_pole hπ P hxe b, h.natDegree_eq]
      have hD : differentialOrder k t P = -d - 1 := by
        have hPos12 : t ≠ 0 := by simpa using hsub 0
        have hCoeffZero2 : P.ord2 t = -d := by simpa using hp 0
        have := (valuation_derivative_eq_sub_one P hPos12 (by rw [hCoeffZero2]; push_cast; exact neg_ne_zero.2 (Nat.cast_ne_zero.2 h.pos.ne'))).2
        rw [differentialOrder, this, hCoeffZero2]
      have hm' : (r : ℤ) * d ≤ m := by exact_mod_cast hm
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, hxe]
      refine ⟨by norm_num; nlinarith, fun i hi => ?_⟩
      have := (P.order_pos_iff_valuation_lt_one (hsub _)).2 hi
      rw [hp] at this
      omega
  refine ⟨hEtaNeZero, ?_, fun P i hi => (main P).2 i hi⟩
  rw [pluricanonicalSpace, mem_riemann_roch_iff_neg_le_order hEtaNeZero]
  intro P
  have := (main P).1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  linarith

omit [CharZero k] in
theorem IsBranchedProjectionData.fibre_degree_and_order_bounds (h : IsBranchedProjectionData ξ s π d a) (b : k) :
    aeval ξ π - algebraMap k K b ≠ 0 ∧
      (principalDivisorOfFunction k (aeval ξ π - algebraMap k K b))⁺.degree = ((8 * genus2 k K - 8) * d : ℕ) ∧
      (∀ P : Place2 k K, P.ord2 (aeval ξ π - algebraMap k K b) ≤ ((8 * genus2 k K - 8) * d : ℕ)) ∧
      Finite {P : Place2 k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ∧
      Nat.card {P : Place2 k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ≤ (8 * genus2 k K - 8) * d := by
  have hξ := h.is_separating_parameter2
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  obtain ⟨hTrans12, hfin⟩ := transcendental_aeval_and_finrank hξ.1 hπ
  have hs := transcendental_sub_algebraMap3 hTrans12 b
  have hfNeZero2 : aeval ξ π - algebraMap k K b ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have hdeg : (finrank k⟮ξ⟯ K : ℤ) = 8 * genus2 k K - 8 := by
    rw [← degree_pole_divisor_eq_finrank hξ.1, h.chart_x_pole_divisor_eq, map_add, degree_principal_divisor, zero_add, map_zsmul, (degree_and_dimension_differentialDivisor hξ).1, smul_eq_mul]
    push_cast
    ring
  have hg := h.two_le_genus
  have hrank : finrank k⟮aeval ξ π⟯ K = (8 * genus2 k K - 8) * d := by
    have : finrank k⟮ξ⟯ K = 8 * genus2 k K - 8 := by omega
    rw [hfin, h.natDegree_eq, this, mul_comm]
  have hFinrank7 : finrank k⟮aeval ξ π - algebraMap k K b⟯ K = (8 * genus2 k K - 8) * d := by
    have e : k⟮aeval ξ π - algebraMap k K b⟯ = k⟮aeval ξ π⟯ := by
      rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
    rw [e, hrank]
  set f := aeval ξ π - algebraMap k K b with hfDef
  have hsupp : {P : Place2 k K | P.1 f < 1} ⊆ ((principalDivisorOfFunction k f)⁺.support : Set (Place2 k K)) := by
    intro P hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, posPart_divisor_apply]
    have := (P.order_pos_iff_valuation_lt_one hfNeZero2).2 hP
    omega
  have hcard : ((principalDivisorOfFunction k f)⁺.support.card : ℤ) ≤ (principalDivisorOfFunction k f)⁺.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := Finsupp.mem_support_iff.1 hP
    rw [posPart_divisor_apply] at this ⊢
    push_cast
    omega
  refine ⟨hfNeZero2, by rw [degree_zero_divisor_eq_finrank hs, hFinrank7], fun P => hrank ▸ order_sub_const_le_finrank hTrans12 P b,
    ((principalDivisorOfFunction k f)⁺.support.finite_toSet.subset hsupp).to_subtype, ?_⟩
  have hmono : Nat.card {P : Place2 k K // P.1 f < 1} ≤ (principalDivisorOfFunction k f)⁺.support.card := by
    have := Nat.card_mono (principalDivisorOfFunction k f)⁺.support.finite_toSet hsupp
    rw [Nat.card_coe_set_eq (s := ((principalDivisorOfFunction k f)⁺.support : Set (Place2 k K))), Set.ncard_coe_finset] at this
    exact this
  have hd : (principalDivisorOfFunction k f)⁺.degree = (((8 * genus2 k K - 8) * d : ℕ) : ℤ) := by rw [degree_zero_divisor_eq_finrank hs, hFinrank7]
  have : ((principalDivisorOfFunction k f)⁺.support.card : ℤ) ≤ (((8 * genus2 k K - 8) * d : ℕ) : ℤ) := hd ▸ hcard
  exact hmono.trans (by exact_mod_cast this)

end ArithmeticCore.FrobeniusProjectiveFiltration
