/- Reading edition
Under the branch conditions, proves that the sum of fiber contributions from a
pluricanonical section weighted by a polynomial of degree at most p vanishes.
-/

module
public import P.Arithmetic.W.WittLiftBranchSumFormula
public import P.Arithmetic.R.RectangleAtlasAndBranchConditions
public import P.Arithmetic.L.LocalDerivativeValuationBounds
public import P.Arithmetic.P.PolynomialCoversAndCriticalValues

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem fiber_index_eq_of_valuation_lt_one {t : K} {ι : Type} {a : ι → k} (ha : Function.Injective a) (P : Place2 k K)
    {i j : ι} (hi : P.1 (t - algebraMap k K (a i)) < 1) (hj : P.1 (t - algebraMap k K (a j)) < 1) : i = j := by
  refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
  have h2 : algebraMap k K (a i - a j) = (t - algebraMap k K (a j)) - (t - algebraMap k K (a i)) := by
    rw [map_sub]; ring
  have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
  rw [← h2, P.2.2 _ hij] at h3
  exact lt_irrefl _ h3

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem valuation_aeval_le_exp_mul (P : Place2 k K) {t : K} {n : ℤ} (hn : 0 ≤ n) (ht : P.1 t ≤ WithZero.exp n)
    {E : k[X]} {p : ℕ} (hE : E.natDegree ≤ p) : P.1 (aeval t E) ≤ WithZero.exp (p * n) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hE)]
  refine P.1.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (valuation_constant_le_one P _)).trans ((pow_le_pow_left₀ zero_le ht i).trans ?_)
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
  have hip : (i : ℤ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul_of_nonneg_right hip hn

theorem BranchSetup.BranchConditions.sum_fiber_polynomial_terms_eq_zero {σ : RectangleRepresentation} {β : BranchSetup σ} {ξ : K} {sec : σ.coefficientSpace → K}
    {π : k[X]} {a : Fin β.r → k} (h : β.BranchConditions ξ sec π a) (hξ : IsSeparatingElement k ξ) (hd : (β.d : k) ≠ 0) {p : ℕ}
    {f : K} (hf : f ∈ pluricanonicalSpace k ξ (p + 1)) {E : k[X]} (hE : E.natDegree ≤ p) :
    ∑ i, residueSum k (aeval ξ π) (fiberSupportedValue (aeval ξ π) (a i)
      (f / derivativeWrt k ξ (aeval ξ π) ^ (p + 1) * aeval (aeval ξ π) E)) = 0 := by
  classical
  set t := aeval ξ π with htDef
  have ht : IsSeparatingElement k t := h.is_separating_parameter2
  have hD : derivativeWrt k ξ t ≠ 0 := (isSeparating_iff_derivative_ne_zero hξ).1 ht
  have hPos12 : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    ht.1 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
  have hWAux2 : ∀ P : Place2 k K, differentialDivisor k t P = differentialDivisor k ξ P + P.ord2 (derivativeWrt k ξ t) := fun P => by
    have := congrArg (fun D : Divisor3 k K => D P) (differentialDivisor_change hξ ht)
    simpa only [Finsupp.add_apply, principal_divisor_apply] using this
  have hf' : f ∈ combinedStageValue (((p + 1 : ℕ) : ℤ) • differentialDivisor k ξ) := hf
  have hq : ∀ P : Place2 k K, P.1 (f / derivativeWrt k ξ t ^ (p + 1)) ≤ WithZero.exp (((p : ℤ) + 1) * differentialDivisor k t P) := by
    intro P
    rcases eq_or_ne f 0 with rfl | hfNe13
    · simp
    have hPowBound8 : (derivativeWrt k ξ t ^ (p + 1))⁻¹ = derivativeWrt k ξ t ^ (-((p + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
    have hNonzero : (derivativeWrt k ξ t ^ (p + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hD)
    have hValEq : P.ord2 (f / derivativeWrt k ξ t ^ (p + 1)) = P.ord2 f - ((p : ℤ) + 1) * P.ord2 (derivativeWrt k ξ t) := by
      rw [div_eq_mul_inv, P.order_mul3 hfNe13 hNonzero, hPowBound8, P.order_zpow2]; push_cast; ring
    have hfP := (mem_riemann_roch_iff_neg_le_order hfNe13).1 hf' P
    simp only [Finsupp.smul_apply, smul_eq_mul] at hfP
    push_cast at hfP
    rw [P.v_eq_sum_V (div_ne_zero hfNe13 (pow_ne_zero _ hD)), WithZero.exp_le_exp, hValEq, hWAux2 P]
    nlinarith [hfP]
  set g := f / derivativeWrt k ξ t ^ (p + 1) * aeval t E with hgDef2
  have hPlaceBound8 : ∀ P : Place2 k K, (∀ i, ¬P.1 (t - algebraMap k K (a i)) < 1) →
      P.1 g ≤ WithZero.exp (differentialDivisor k t P) := by
    intro P hP
    rw [hgDef2, map_mul]
    by_cases hXiSpec5 : P.1 ξ ≤ 1
    · have h0 : differentialDivisor k t P = 0 := by rw [differentialDivisor_apply ht]; exact h.degreeEq2 P hXiSpec5 hP
      have hEBound : P.1 (aeval t E) ≤ 1 := valuation_aeval_le_one4 P (valuation_aeval_le_one4 P hXiSpec5 π) E
      have hqAux2 := hq P
      rw [h0, mul_zero, WithZero.exp_zero] at hqAux2
      rw [h0, WithZero.exp_zero]
      exact mul_le_one' hqAux2 hEBound
    · obtain ⟨-, hdeg⟩ := h.infinity P hXiSpec5
      have htne : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
      have hn : ((P.ord2 t : ℤ) : k) ≠ 0 := by rw [hdeg]; push_cast; exact neg_ne_zero.2 hd
      have hW : differentialDivisor k t P = -(β.d : ℤ) - 1 := by
        rw [differentialDivisor_apply ht, differentialOrder, (valuation_derivative_eq_sub_one P htne hn).2, hdeg]
      have hEAux : P.1 (aeval t E) ≤ WithZero.exp (p * (β.d : ℤ)) :=
        valuation_aeval_le_exp_mul P (Int.natCast_nonneg _) (by rw [P.v_eq_sum_V htne, hdeg, neg_neg]) hE
      refine (mul_le_mul' (hq P) hEAux).trans ?_
      rw [← WithZero.exp_add, WithZero.exp_le_exp, hW]
      nlinarith [Int.natCast_nonneg p]
  have hmem : ∀ i, fiberSupportedValue t (a i) g ∈ adeleSpace k K := fun i =>
    adeles_mem_of_finite_bad ((finite_valuation_ne_one3 (hPos12 (a i))).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [fiberSupportedValue, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  have hsum : (∑ i, fiberSupportedValue t (a i) g) ∈ adeleSpace k K := Submodule.sum_mem _ fun i _ => hmem i
  have hRest : ((fun _ => g) - ∑ i, fiberSupportedValue t (a i) g) ∈ boundedAdeleSpace (differentialDivisor k t) := by
    show ∀ P, _
    intro P
    simp only [Pi.sub_apply, Finset.sum_apply]
    by_cases hP : ∃ i, P.1 (t - algebraMap k K (a i)) < 1
    · obtain ⟨i, hi⟩ := hP
      rw [Finset.sum_eq_single i (fun j _ hji => by
          simp only [fiberSupportedValue, show ¬P.1 (t - algebraMap k K (a j)) < 1 from
            fun hj => hji (fiber_index_eq_of_valuation_lt_one h.injective P hj hi), ↓reduceIte])
        (fun hi' => absurd (Finset.mem_univ i) hi')]
      simp only [fiberSupportedValue, hi, ↓reduceIte, sub_self, map_zero, zero_le]
    · rw [not_exists] at hP
      rw [Finset.sum_eq_zero fun i _ => by simp only [fiberSupportedValue, hP i, ↓reduceIte], sub_zero]
      exact hPlaceBound8 P hP
  have key := residueSum_sub ht (constant_mem_adeles g) hsum
  rw [residueSum_of_mem_divisorSpace ht hRest, residueSum_const ht] at key
  rw [← residueSum_finset_sum ht _ fun i _ => hmem i]
  linear_combination key

end ArithmeticCore.FrobeniusProjectiveFiltration
