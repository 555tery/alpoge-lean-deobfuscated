/- Reading edition
Combines polynomial frame identities, atlas hypotheses, and valuation estimates to derive
branch conditions for both explicit and parameterized branch data.
-/

module
public import P.Arithmetic.C.ChartSystemWeightedQuotients
public import P.Arithmetic.P.PolynomialCoversAndCriticalValues

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K] {σ : RectangleRepresentation} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.coefficientSpace → k[X][Y]}

section Helpers

variable {x y : K} {H : k[X][Y]} {n : ℕ}

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem section_eval_eq_of_dvd_sub (hH : aevalAeval x y H = 0) {w : ℕ} {u v : k[X][Y]} (h : H ∣ u - v) :
    normalizedEval x y H n w u = normalizedEval x y H n w v := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg (aevalAeval x y) hc
  rw [map_sub, map_mul, hH, zero_mul, sub_eq_zero] at e
  rw [normalizedEval, normalizedEval, e]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem section_eval_weight_zero (u : k[X][Y]) : normalizedEval x y H n 0 u = aevalAeval x y u := by
  simp [normalizedEval]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem section_eval_add (w : ℕ) (u v : k[X][Y]) :
    normalizedEval x y H n w (u + v) = normalizedEval x y H n w u + normalizedEval x y H n w v := by
  simp [normalizedEval, add_div]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem section_eval_sum {α : Type} (s : Finset α) (w : ℕ) (u : α → k[X][Y]) :
    normalizedEval x y H n w (∑ a ∈ s, u a) = ∑ a ∈ s, normalizedEval x y H n w (u a) := by
  simp [normalizedEval, map_sum, Finset.sum_div]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem order_pow12 (P : Place2 k K) (f : K) (m : ℕ) : P.ord2 (f ^ m) = m * P.ord2 f := by
  rw [← zpow_natCast, P.order_zpow2]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem neg_divisor_le_order_of_mem {P : Place2 k K} {D : Divisor3 k K} {f : K} (hf : f ≠ 0) (h : f ∈ combinedStageValue D) :
    -D P ≤ P.ord2 f := by
  have h' : P.1 f ≤ WithZero.exp (D P) := h P
  rw [P.v_eq_sum_V hf, WithZero.exp_le_exp] at h'
  omega

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem attains_bound_iff_order_eq {P : Place2 k K} {D : Divisor3 k K} {f : K} (hf : f ≠ 0) :
    AttainsDivisorBound D f P ↔ P.ord2 f = -D P := by
  rw [AttainsDivisorBound, P.v_eq_sum_V hf]
  constructor
  · intro h
    have := WithZero.exp_injective h
    omega
  · intro h
    rw [h, neg_neg]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem ne_zero_of_attains_bound {P : Place2 k K} {D : Divisor3 k K} {f : K} (h : AttainsDivisorBound D f P) : f ≠ 0 := by
  rintro rfl
  rw [AttainsDivisorBound, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem valuation_lt_of_order_gt2 {P : Place2 k K} {a b : K} (hb : b ≠ 0) (h : a ≠ 0 → P.ord2 b < P.ord2 a) : P.1 a < P.1 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_lt_iff.2 ((_root_.map_ne_zero _).2 hb)
  · rw [P.v_eq_sum_V ha, P.v_eq_sum_V hb, WithZero.exp_lt_exp]
    have := h ha
    omega

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem valuation_aeval_le_one2 (P : Place2 k K) {x : K} (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (P.order_nonneg_iff_valuation_le_one2 _).1 (by rw [P.order_algebraMap])
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial j a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]
    exact mul_le_one' h hx

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem valuation_algebraMap_le_one4 (P : Place2 k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 :=
  (P.order_nonneg_iff_valuation_le_one2 _).1 (by rw [P.order_algebraMap])

end Helpers

theorem BranchSetup.BranchIdentities.branch_conditions {β : BranchSetup σ} {π : k[X]} {a : Fin β.r → k}
    (h : β.BranchIdentities (G σ.baseChart) N π a) (hA : σ.IsPlaneAtlas ξ υ G N) (hd : π.natDegree = β.d)
    (ha : Function.Injective a) : β.BranchConditions ξ (σ.sectionValue3 ξ υ G N) π a := by
  obtain ⟨hSizeBound29, hsep, hΔ⟩ := hA.to_chart_system.base_chart_properties
  have hGNonneg : aevalAeval ξ υ (G σ.baseChart) = 0 := hSizeBound29.aeval_eq_zero
  have hPiNeZero : 0 < π.natDegree := hd ▸ β.d_pos
  set n := σ.chartDegree2
  set t := aeval ξ π with ht
  set f := σ.sectionValue3 ξ υ G N
  set s0 := σ.s σ.baseChart 0
  set τ : Fin β.r → K := fun i => t - algebraMap k K (a i) with hτ
  have htTranscendental : Transcendental k t := (transcendental_aeval_and_finrank hsep.1 hPiNeZero).1
  have hTauNonneg : ∀ i, τ i ≠ 0 := fun i e => htTranscendental (by
    rw [hτ, sub_eq_zero] at e
    rw [e]
    exact isAlgebraic_algebraMap _)
  have hSection : ∀ s, f s = normalizedEval ξ υ (G σ.baseChart) n (σ.wt s) (N s) := fun s => rfl
  have hWeight8 : σ.wt s0 = 4 := σ.sectionWeight _ _
  have hCardAux4 : σ.chartTriple ξ υ G N σ.baseChart 0 = f s0 := by
    rw [hSection, hWeight8]
    rfl
  have hNeZeroAux : f s0 ≠ 0 := hCardAux4 ▸ hA.to_chart_system.ne_zero σ.baseChart
  have e1 : (∏ i, τ i) * f s0 ^ β.m = f β.eta * aeval ξ (derivative π) := by
    have e := section_eval_eq_of_dvd_sub (n := n) (w := 4 * β.m) hGNonneg h.eta
    have L : normalizedEval ξ υ (G σ.baseChart) n (4 * β.m)
        ((∏ i, C (π - C (a i))) * N s0 ^ β.m) = (∏ i, τ i) * f s0 ^ β.m := by
      rw [show 4 * β.m = 0 + β.m * 4 by ring, weightedQuotient_mul, weightedQuotient_pow, section_eval_weight_zero, map_prod, hSection,
        hWeight8]
      simp [hτ, ht]
    have R : normalizedEval ξ υ (G σ.baseChart) n (4 * β.m)
        (N β.eta * (C (derivative π) * derivative (G σ.baseChart) ^ σ.chartDegree2)) =
        f β.eta * aeval ξ (derivative π) := by
      rw [← β.wtEta, weightedQuotient_mul, hSection]
      congr 1
      rw [normalizedEval, map_mul, map_pow, aevalAeval_C, one_mul, mul_div_assoc, div_self (pow_ne_zero _ hΔ),
        mul_one]
    rw [← L, ← R]
    exact e
  have e2 : ∀ i e, τ i * f (β.bot i e) = f (β.top i e) * f β.eta ^ (e.val + 1) := by
    intro i e
    have e' := section_eval_eq_of_dvd_sub (n := n) (w := σ.wt (β.bot i e)) hGNonneg (h.factor i e)
    have L : normalizedEval ξ υ (G σ.baseChart) n (σ.wt (β.bot i e)) (C (π - C (a i)) * N (β.bot i e)) =
        τ i * f (β.bot i e) := by
      rw [← zero_add (σ.wt (β.bot i e)), weightedQuotient_mul, section_eval_weight_zero]
      simp [hτ, ht, hSection]
    have R : normalizedEval ξ υ (G σ.baseChart) n (σ.wt (β.bot i e)) (N (β.top i e) * N β.eta ^ (e.val + 1)) =
        f (β.top i e) * f β.eta ^ (e.val + 1) := by
      rw [β.eq_zero_of_large_weight, weightedQuotient_mul, weightedQuotient_pow]
    rw [← L, ← R]
    exact e'
  have e3 : ∀ i, f s0 ^ β.M = τ i * f (β.mid2 i) +
      ∑ e, f (β.inner2 i e) * (f (β.top i e) * f (β.bot i e)) := by
    intro i
    have e' := section_eval_eq_of_dvd_sub (n := n) (w := 4 * β.M) hGNonneg (h.hCoeffDvd2 i)
    have L : normalizedEval ξ υ (G σ.baseChart) n (4 * β.M) (N s0 ^ β.M) = f s0 ^ β.M := by
      rw [show 4 * β.M = β.M * 4 by ring, weightedQuotient_pow, hSection, hWeight8]
    have R : normalizedEval ξ υ (G σ.baseChart) n (4 * β.M) (C (π - C (a i)) * N (β.mid2 i) +
        ∑ e, N (β.inner2 i e) * (N (β.top i e) * N (β.bot i e))) =
        τ i * f (β.mid2 i) + ∑ e, f (β.inner2 i e) * (f (β.top i e) * f (β.bot i e)) := by
      rw [section_eval_add, section_eval_sum]
      congr 1
      · rw [← β.wtMid i, ← zero_add (σ.wt (β.mid2 i)), weightedQuotient_mul, section_eval_weight_zero]
        simp [hτ, ht, hSection]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [← β.wtSum i e, ← mul_assoc, weightedQuotient_mul, weightedQuotient_mul, mul_assoc]
    rw [← L, ← R]
    exact e'
  have hProd3 : (∏ i, τ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hTauNonneg i
  have hProdAux8 : (∏ i, τ i) * f s0 ^ β.m ≠ 0 := mul_ne_zero hProd3 (pow_ne_zero _ hNeZeroAux)
  rw [e1] at hProdAux8
  have hFactor3 : f β.eta ≠ 0 := left_ne_zero_of_mul hProdAux8
  have hDerivPiNe : aeval ξ (derivative π) ≠ 0 := right_ne_zero_of_mul hProdAux8
  have hdt : derivativeWrt k ξ t = aeval ξ (derivative π) := by
    rw [ht, Derivation.map_aeval, derivative_self hsep, smul_eq_mul, mul_one]
  have htSpec : IsSeparatingElement k t := (isSeparating_iff_derivative_ne_zero hsep).2 (hdt ▸ hDerivPiNe)
  have hPlace2 : ∀ P, differentialOrder k t P = differentialDivisor k ξ P + P.ord2 (aeval ξ (derivative π)) := by
    intro P
    rw [← differentialDivisor_apply htSpec, differentialDivisor_change hsep htSpec, Finsupp.add_apply, principal_divisor_apply, hdt]
  have hLow4 : ∀ (P : Place2 k K) s, f s ≠ 0 → -(σ.wt s * differentialDivisor k ξ P) ≤ P.ord2 (f s) := by
    intro P s hs
    have := neg_divisor_le_order_of_mem (P := P) hs (hA.mem s)
    simpa [Finsupp.smul_apply, smul_eq_mul] using this
  have hValOne4 : ∀ P : Place2 k K, P.ord2 (∏ i, τ i) + β.m * P.ord2 (f s0) =
      P.ord2 (f β.eta) + P.ord2 (aeval ξ (derivative π)) := by
    intro P
    have := congrArg P.ord2 e1
    rwa [P.order_mul3 hProd3 (pow_ne_zero _ hNeZeroAux), P.order_mul3 hFactor3 hDerivPiNe, order_pow12] at this
  have hOrderBase : ∀ P : Place2 k K, P.1 ξ ≤ 1 → P.ord2 (f s0) = -(4 * differentialDivisor k ξ P) := by
    intro P hP
    have hc := ((hA.chart2 σ.baseChart).toBasePointFreeGeneratingTriple.valuation_le_one_iff_nonvanishing P).1
      (by rw [← RectangleRepresentation.chartX3, hA.xEq]; exact hP)
    rw [hCardAux4] at hc
    rw [(attains_bound_iff_order_eq hNeZeroAux).1 hc]
    simp [Finsupp.smul_apply]
  have hinf : ∀ P : Place2 k K, ¬P.1 ξ ≤ 1 → P.ord2 ξ = -1 ∧ P.ord2 t = -β.d := by
    intro P hP
    have h1 := hA.degreeEq2 P
    have h2 : P.ord2 ξ < 0 := lt_of_not_ge fun c => hP ((P.order_nonneg_iff_valuation_le_one2 _).1 c)
    have hξ : P.ord2 ξ = -1 := by omega
    refine ⟨hξ, ?_⟩
    have e := congrArg (· P) (pole_divisor_aeval ξ hPiNeZero)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, principal_divisor_apply, hξ] at e
    rw [hd] at e
    have hdNonneg : (0 : ℤ) < β.d := by exact_mod_cast β.d_pos
    rw [← ht, show max (- -1 : ℤ) 0 = 1 by norm_num, mul_one] at e
    omega
  have hreg : ∀ P : Place2 k K, P.1 ξ ≤ 1 → P.1 t ≤ 1 := fun P hP => valuation_aeval_le_one2 P hP π
  have hTauLeOne4 : ∀ (P : Place2 k K) i, P.1 ξ ≤ 1 → P.1 (τ i) ≤ 1 := fun P i hP =>
    P.1.map_sub_le (hreg P hP) (valuation_algebraMap_le_one4 P _)
  have hOrderNonneg : ∀ P : Place2 k K, P.1 ξ ≤ 1 → 0 ≤ differentialOrder k t P := fun P hP =>
    (P.order_nonneg_iff_valuation_le_one2 _).2 (valuation_derivative_le_one P (hreg P hP))
  refine ⟨ha, htSpec, ?_, ?_, hinf⟩
  ·
    intro P hP hTauMem3
    have hu : ∀ i, P.1 (τ i) = 1 := fun i => le_antisymm (hTauLeOne4 P i hP) (not_lt.1 (hTauMem3 i))
    have hpr : P.ord2 (∏ i, τ i) = 0 := by
      rw [Place2.ord2, map_prod, Finset.prod_eq_one fun i _ => hu i]
      simp
    have h1 := hValOne4 P
    have h2 := hOrderBase P hP
    have h3 := hLow4 P β.eta hFactor3
    have h4 := hPlace2 P
    have h5 := hOrderNonneg P hP
    have hw := β.wtEta
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast hw
    rw [hpr, h2] at h1
    show differentialOrder k t P = 0
    have key : differentialOrder k t P = -(P.ord2 (f β.eta) + σ.wt β.eta * differentialDivisor k ξ P) := by
      linear_combination h4 - h1 + (differentialDivisor k ξ P) * hw'
    linarith
  ·
    intro P i hPi
    have hVal5 : P.1 (τ i) < 1 := hPi
    have hP : P.1 ξ ≤ 1 := by
      by_contra hP
      have h1 := (hinf P hP).2
      have hti : t = τ i + algebraMap k K (a i) := by simp [hτ]
      have h2 : P.1 t ≤ 1 := by
        rw [hti]
        exact P.1.map_add_le hVal5.le (valuation_algebraMap_le_one4 P _)
      have := (P.order_nonneg_iff_valuation_le_one2 t).2 h2
      have := β.d_pos
      omega
    have hu : ∀ j, j ≠ i → P.1 (τ j) = 1 := by
      intro j hj
      have hij : a i - a j ≠ 0 := sub_ne_zero.2 fun e => hj (ha e).symm
      have hji : τ j = algebraMap k K (a i - a j) + τ i := by
        simp only [hτ, map_sub]
        ring
      rw [hji, Valuation.map_add_eq_of_lt_left, P.2.2 _ hij]
      rw [P.2.2 _ hij]
      exact hVal5
    have hpr : P.ord2 (∏ j, τ j) = P.ord2 (τ i) := by
      unfold Place2.ord2
      rw [map_prod, Finset.prod_eq_single i (fun j _ hj => hu j hj) (fun h => absurd (Finset.mem_univ i) h)]
    have hTauOrderPos : 1 ≤ P.ord2 (τ i) := by
      have := (P.order_pos_iff_valuation_lt_one (hTauNonneg i)).2 hVal5
      omega
    have h0 := hOrderBase P hP
    have hg0 : f s0 ^ β.M ≠ 0 := pow_ne_zero _ hNeZeroAux
    have hOrderBasePow : P.ord2 (f s0 ^ β.M) = -(4 * β.M * differentialDivisor k ξ P) := by
      rw [order_pow12, h0]
      ring
    obtain ⟨e, he0, he⟩ : ∃ e, f (β.inner2 i e) * (f (β.top i e) * f (β.bot i e)) ≠ 0 ∧
        P.ord2 (f (β.inner2 i e) * (f (β.top i e) * f (β.bot i e))) ≤ P.ord2 (f s0 ^ β.M) := by
      by_contra hNonzero
      push Not at hNonzero
      have hlt : P.1 (τ i * f (β.mid2 i) + ∑ e, f (β.inner2 i e) * (f (β.top i e) * f (β.bot i e))) <
          P.1 (f s0 ^ β.M) := by
        refine Valuation.map_add_lt _ (valuation_lt_of_order_gt2 hg0 fun hc => ?_)
          (Valuation.map_sum_lt _ ((_root_.map_ne_zero _).2 hg0) fun e _ => valuation_lt_of_order_gt2 hg0 (hNonzero e))
        have hc' := right_ne_zero_of_mul hc
        rw [P.order_mul3 (hTauNonneg i) hc', hOrderBasePow]
        have hl := hLow4 P (β.mid2 i) hc'
        have hw : ((σ.wt (β.mid2 i) : ℕ) : ℤ) = 4 * β.M := by exact_mod_cast β.wtMid i
        rw [hw] at hl
        linarith
      rw [← e3 i] at hlt
      exact lt_irrefl _ hlt
    have hc0 := left_ne_zero_of_mul he0
    have htBound5 := right_ne_zero_of_mul he0
    have hPos12 := left_ne_zero_of_mul htBound5
    have hNonneg6 := right_ne_zero_of_mul htBound5
    rw [P.order_mul3 hc0 htBound5, P.order_mul3 hPos12 hNonneg6, hOrderBasePow] at he
    have lc := hLow4 P _ hc0
    have lt := hLow4 P _ hPos12
    have lb := hLow4 P _ hNonneg6
    have hW : ((σ.wt (β.inner2 i e) : ℕ) : ℤ) + σ.wt (β.top i e) + σ.wt (β.bot i e) = 4 * β.M := by
      exact_mod_cast β.wtSum i e
    have hDomainAux : (σ.wt (β.inner2 i e) : ℤ) * differentialDivisor k ξ P + σ.wt (β.top i e) * differentialDivisor k ξ P +
        σ.wt (β.bot i e) * differentialDivisor k ξ P = 4 * β.M * differentialDivisor k ξ P := by
      rw [← hW]
      ring
    have hOrderTop : P.ord2 (f (β.top i e)) = -(σ.wt (β.top i e) * differentialDivisor k ξ P) := by linarith
    have hOrderBot : P.ord2 (f (β.bot i e)) = -(σ.wt (β.bot i e) * differentialDivisor k ξ P) := by linarith
    have hf2 := congrArg P.ord2 (e2 i e)
    rw [P.order_mul3 (hTauNonneg i) hNonneg6, P.order_mul3 hPos12 (pow_ne_zero _ hFactor3), order_pow12, hOrderTop, hOrderBot] at hf2
    push_cast at hf2
    have hwb : ((σ.wt (β.bot i e) : ℕ) : ℤ) = σ.wt (β.top i e) + (e.val + 1) * σ.wt β.eta := by
      exact_mod_cast β.eq_zero_of_large_weight i e
    have hfac : P.ord2 (τ i) = (e.val + 1) * (P.ord2 (f β.eta) + σ.wt β.eta * differentialDivisor k ξ P) := by
      linear_combination hf2 + differentialDivisor k ξ P * hwb
    have h1 := hValOne4 P
    rw [hpr, h0] at h1
    have h4 := hPlace2 P
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast β.wtEta
    have key : differentialOrder k t P = P.ord2 (τ i) - (P.ord2 (f β.eta) + σ.wt β.eta * differentialDivisor k ξ P) := by
      linear_combination h4 - h1 + differentialDivisor k ξ P * hw'
    have hDerivative : derivativeWrt k P.u (τ i) = derivativeWrt k P.u t := by simp [hτ]
    have hDifferentialNe : derivativeWrt k P.u t ≠ 0 := (isSeparating_iff_derivative_ne_zero (uniformizer_isSeparating P)).1 htSpec
    have hb := valuation_derivative_le P (hTauNonneg i)
    rw [hDerivative, P.v_eq_sum_V hDifferentialNe, WithZero.exp_le_exp] at hb
    have hq : P.ord2 (τ i) - 1 ≤ differentialOrder k t P := by
      show _ ≤ P.ord2 (derivativeWrt k P.u t)
      linarith
    have hoLeOne : P.ord2 (f β.eta) + σ.wt β.eta * differentialDivisor k ξ P = 1 := by
      have hle : P.ord2 (f β.eta) + σ.wt β.eta * differentialDivisor k ξ P ≤ 1 := by linarith
      rcases le_or_gt (P.ord2 (f β.eta) + σ.wt β.eta * differentialDivisor k ξ P) 0 with hn | hn
      · have : ((e.val : ℤ) + 1) * (P.ord2 (f β.eta) + σ.wt β.eta * differentialDivisor k ξ P) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
        linarith
      · omega
    refine ⟨e, ?_, ?_, hFactor3, hoLeOne, ?_, ?_⟩
    · show P.ord2 (τ i) = _
      rw [hfac, hoLeOne, mul_one]
    · show differentialOrder k t P = _
      rw [key, hfac, hoLeOne]
      ring
    · rw [attains_bound_iff_order_eq hPos12, hOrderTop]
      simp [Finsupp.smul_apply]
    · rw [attains_bound_iff_order_eq hNonneg6, hOrderBot]
      simp [Finsupp.smul_apply]

theorem BranchSetup.BranchParameterConditions.branch_conditions {β : BranchSetup σ} {x : σ.ChartParameterIndex → k} {y : β.BranchParameterIndex → k}
    (h : BranchSetup.BranchParameterConditions y x) (hA : RectangleRepresentation.RealizesPlaneAtlas x ξ υ) :
    β.BranchConditions ξ (σ.sectionValue3 ξ υ (RectangleRepresentation.equation2 x) (RectangleRepresentation.baseNumerator x)) (BranchSetup.branchPolynomial y)
      (BranchSetup.branchValue y) := by
  have hdeg : (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
    simpa only [← C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j : Fin β.d => y (.coeff j)
  refine h.identities.branch_conditions hA.toIsPlaneAtlas ?_ fun i j hij => ?_
  · rw [BranchSetup.branchPolynomial, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · by_contra hNonzero
    have := h.inverse i j hNonzero
    rw [hij, sub_self, zero_mul] at this
    exact zero_ne_one this

end ArithmeticCore.FrobeniusProjectiveFiltration
