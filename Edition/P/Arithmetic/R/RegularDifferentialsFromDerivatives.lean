/- Reading edition
Bounds derivatives of locally regular functions by the differential divisor and expresses
admissible coefficients as finite sums of regular functions times derivatives of regular
functions.
-/

module
public import P.Arithmetic.P.PoleDivisorsAndRegularFunctionSpaces
public import P.Arithmetic.D.DifferentialDivisorParameterChange

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [hasGraphSizeBound k L] {z t : L}

theorem valuation_deriv_le_exp_divisor (hz : IsSeparatingElement k z) {P : Place2 k L} {f : L} (hf : P.1 f ≤ 1) :
    P.1 (derivativeWrt k z f) ≤ WithZero.exp (differentialDivisor k z P) := by
  rw [derivative_chain_rule2 hz (uniformizer_isSeparating P) f, map_mul, valuation_deriv_uniformizer hz P]
  exact mul_le_of_le_one_right' (valuation_derivative_le_one P hf)

private theorem exists_unit_mul_differential_repr (hz : IsSeparatingElement k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ combinedStageValue (differentialDivisor k z)) {P : Place2 k L} (hP : P.1 t ≤ 1) :
    ∃ a ∈ affineRegularRing k t, P.1 a = 1 ∧ ∃ c ∈ affineRegularRing k t, ∃ b ∈ affineRegularRing k t,
      a * h = c * derivativeWrt k z b := by
  classical
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨1, one_mem _, map_one _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  obtain ⟨m₀, hm₀⟩ := eventually_exists_simple_zero_section ht hP
  obtain ⟨b, hbL, -, hb1, -⟩ := hm₀ m₀ le_rfl ∅
  have hScaleEq : b ∈ affineRegularRing k t := ((mem_pole_space_iff_regular_both t0 m₀).1 hbL).1
  obtain ⟨hZBound5, -⟩ := deriv_order_of_order_one hz hb1
  have hdb := (deriv_order_of_order_one hz hb1).2
  obtain ⟨w, hHtBound⟩ : ∃ w, w * derivativeWrt k z b = h := ⟨_, div_mul_cancel₀ h hZBound5⟩
  have w0 : w ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← hHtBound, zero_mul])
  have hwP : 0 ≤ P.ord2 w := by
    have h1 := (mem_riemann_roch_iff_neg_le_order h0).1 hh P
    rw [← hHtBound, P.order_mul3 w0 hZBound5, hdb] at h1
    omega
  have hH : 0 < ((principalDivisorOfFunction k t)⁻).degree := pole_divisor_degree_pos ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (genus2 k L : ℤ) + ((principalDivisorOfFunction k w)⁻).degree ≤ m :=
    ⟨2 * genus2 k L + ((principalDivisorOfFunction k w)⁻).degree.toNat, by
      have := Int.self_le_toNat ((principalDivisorOfFunction k w)⁻).degree
      push_cast
      linarith⟩
  have hdeg : 2 * (genus2 k L : ℤ) ≤ (m • (principalDivisorOfFunction k t)⁻ - (principalDivisorOfFunction k w)⁻).degree := by
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    have h1 : (m : ℤ) * 1 ≤ m * ((principalDivisorOfFunction k t)⁻).degree :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg m)
    linarith
  obtain ⟨a, hLimitEq, a0, haAux4⟩ := exists_section_attaining_orders hdeg {P}
  have hPMem4 := haAux4 P (Finset.mem_singleton_self P)
  have hESpec : (principalDivisorOfFunction k w)⁻ P = 0 := by rw [pole_divisor_apply, max_eq_right (by omega)]
  rw [Finsupp.sub_apply, Finsupp.smul_apply, pole_divisor_eq_zero_iff.2 hP, hESpec, smul_zero,
    sub_zero, neg_zero] at hPMem4
  have hAMem6 : a ∈ combinedStageValue (m • (principalDivisorOfFunction k t)⁻) := divisor_space_mono (sub_le_self _ (negPart_nonneg _)) hLimitEq
  have hAWMem : a * w ∈ combinedStageValue (m • (principalDivisorOfFunction k t)⁻) := by
    refine (mem_riemann_roch_iff_neg_le_order (mul_ne_zero a0 w0)).2 fun Q => ?_
    have h1 := (mem_riemann_roch_iff_neg_le_order a0).1 hLimitEq Q
    rw [Finsupp.sub_apply, pole_divisor_apply] at h1
    rw [Q.order_mul3 a0 w0]
    have h2 := le_max_left (-Q.ord2 w) 0
    omega
  refine ⟨a, ((mem_pole_space_iff_regular_both t0 m).1 hAMem6).1, by rw [P.v_eq_sum_V a0, hPMem4, neg_zero,
    WithZero.exp_zero], a * w, ((mem_pole_space_iff_regular_both t0 m).1 hAWMem).1, b, hScaleEq, ?_⟩
  rw [mul_assoc, hHtBound]
theorem exists_sum_regular_mul_deriv (hz : IsSeparatingElement k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ combinedStageValue (differentialDivisor k z)) : ∃ (n : ℕ) (a b : Fin n → L), (∀ i, a i ∈ affineRegularRing k t) ∧
      (∀ i, b i ∈ affineRegularRing k t) ∧ h = ∑ i, a i * derivativeWrt k z (b i) := by
  classical
  let A := affineRegularRing k t
  let N : Submodule A L := Submodule.span A (derivativeWrt k z '' (A : Set L))
  let I : Ideal A := N.comap (LinearMap.toSpanSingleton A L h)
  have key (P : Place2 k L) (hP : P.1 t ≤ 1) : ∃ a ∈ I, P.1 (a : L) = 1 := by
    obtain ⟨a, ha, haEq9, c, hc, b, hb, e⟩ := exists_unit_mul_differential_repr hz ht hh hP
    refine ⟨⟨a, ha⟩, ?_, haEq9⟩
    change (⟨a, ha⟩ : A) • h ∈ N
    have e' : (⟨a, ha⟩ : A) • h = (⟨c, hc⟩ : A) • derivativeWrt k z b := e
    rw [e']
    exact N.smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  have htA : t ∈ A := fun _ hP => hP
  have hI : I = ⊤ := by
    by_contra hNonzero
    obtain ⟨P₀, hP₀⟩ := exists_place_valuation_sub_constant_lt_one ht (0 : k)
    obtain ⟨a₀, ha₀, hAZeroLeOne⟩ := key P₀ (by simpa using hP₀.le)
    have hbot : I ≠ ⊥ := fun e => by
      rw [e, Submodule.mem_bot] at ha₀
      rw [ha₀] at hAZeroLeOne
      simp at hAZeroLeOne
    obtain ⟨P, hA3, hIntegrable2⟩ := exists_place_over_nonzero_ideal A I hbot hNonzero
    obtain ⟨a, ha, haEq9⟩ := key P (hA3 t htA)
    exact (hIntegrable2 a ha).ne haEq9
  have h1 : h ∈ N := by
    have h2 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h2
  obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 h1
  choose b hb hbg using fun i => (g i).2
  refine ⟨n, fun i => f i, b, fun i => (f i).2, hb, ?_⟩
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbg i]
  rfl

end ArithmeticCore.FrobeniusProjectiveFiltration
