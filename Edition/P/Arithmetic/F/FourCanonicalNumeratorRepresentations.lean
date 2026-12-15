/- Reading edition
Constructs bounded polynomial numerators for pluricanonical sections, proves the converse
using two covering charts, and characterizes scalar multiples through preservation of
four-canonical sections.
-/

module
public import P.Arithmetic.F.FourCanonicalChartDescentAndCover
public import P.Arithmetic.P.PolynomialCoversAndCriticalValues

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

section Local

variable {k L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] [hasGraphSizeBound k L]

private theorem differential_order_le_degree_sub_one {U V : L} {G : k[X][Y]} (hLabelBound : IsPlaneModel U V G) {P : Place2 k L}
    (hU : P.1 U ≤ 1) : differentialOrder k U P ≤ G.natDegree - 1 := by
  have hs := Place2.valuation_sub_ev_lt_one P hU
  have hfNeZero2 : U - algebraMap k L (P.ev U) ≠ 0 := fun h0 =>
    hLabelBound.transcendental (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.ord2 (U - algebraMap k L (P.ev U)) := (P.order_pos_iff_valuation_lt_one hfNeZero2).2 hs
  have hle := order_sub_const_le_finrank hLabelBound.transcendental P (P.ev U)
  rw [← hLabelBound.natDegree_eq] at hle
  have hValEq := (valuation_derivative_eq_sub_one P hfNeZero2 (Int.cast_ne_zero.2 hpos.ne')).2
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at hValEq
  rw [differentialOrder, hValEq]
  omega

private theorem mul_derivative_pow_mem_pole_space {U V : L} {G : k[X][Y]} (hLabelBound : IsPlaneModel U V G) (hsep : IsSeparatingElement k U)
    (hd : TotalDegreeLE G.natDegree G) (hG : aevalAeval U V (derivative G) ≠ 0) {m : ℕ} (hm : 0 < m) {h : L}
    (hh : h ∈ pluricanonicalSpace k U m) :
    h * aevalAeval U V (derivative G) ^ (m * G.natDegree - 1) ∈
      combinedStageValue ((((m * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (principalDivisorOfFunction k U)⁻) := by
  set n := G.natDegree
  set degreeFactor3 := aevalAeval U V (derivative G)
  have hn1 : 1 ≤ n := hLabelBound.nat_degree_pos
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (by omega))
  rcases eq_or_ne h 0 with rfl | hhNonneg2
  · rw [zero_mul]
    exact zero_mem _
  have hUNeZero : U ≠ 0 := by
    rintro rfl
    exact hLabelBound.transcendental isAlgebraic_zero
  have hV := mem_weighted_space_of_monic_relation hUNeZero hLabelBound.monic hd hLabelBound.aeval_eq_zero
  have hGEstimate := Finsupp.le_def.1 ((mem_riemann_roch_iff_effective hG).1 (aevalAeval_mem_weighted_space hUNeZero hV hd.derivative2))
  have hReduction6 := Finsupp.le_def.1 ((mem_riemann_roch_iff_effective hhNonneg2).1 hh)
  rw [mem_riemann_roch_iff_effective (mul_ne_zero hhNonneg2 (pow_ne_zero _ hG)), Finsupp.le_def]
  intro P
  have a1 := hReduction6 P
  have a2 := hGEstimate P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul, principal_divisor_apply, differentialDivisor_apply hsep] at a1 a2 ⊢
  rw [P.order_mul3 hhNonneg2 (pow_ne_zero _ hG), ← zpow_natCast, P.order_zpow2]
  have hneg : (principalDivisorOfFunction k U)⁻ P = max (-P.ord2 U) 0 := by
    rw [← principal_divisor_apply (k := k)]
    rfl
  rw [hneg] at a2 ⊢
  have hM : ((m * n - 1 : ℕ) : ℤ) = m * n - 1 := by push_cast [Nat.cast_sub hmn]; ring
  have hn' : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  push_cast [Nat.cast_mul, hM, hn'] at a2 ⊢
  have hMBound : (0 : ℤ) ≤ m * n - 1 := by rw [← hM]; positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  by_cases hU : P.1 U ≤ 1
  · have hUo : 0 ≤ P.ord2 U := (P.order_nonneg_iff_valuation_le_one2 U).2 hU
    rw [max_eq_right (by omega)] at a2 ⊢
    have hV' := valuation_root_le_one_of_monic P hLabelBound.monic hLabelBound.aeval_eq_zero hU
    have hGLe := valuation_aevalAeval_le_one P hU hV' (derivative G)
    have hOrder7 : 0 ≤ P.ord2 degreeFactor3 := (P.order_nonneg_iff_valuation_le_one2 _).2 hGLe
    by_cases hGood : P.1 degreeFactor3 = 1
    · have h0 := IsRegularChartAt.differentialOrder_eq_zero ⟨hU, hGood⟩ hLabelBound.monic hLabelBound.aeval_eq_zero hLabelBound.heightBound22
      rw [h0] at a1
      nlinarith [mul_nonneg hMBound hOrder7]
    · have hOneLe33 : 1 ≤ P.ord2 degreeFactor3 := (P.order_pos_iff_valuation_lt_one hG).2 (lt_of_le_of_ne hGLe hGood)
      have hdx := differential_order_le_degree_sub_one hLabelBound hU
      have hValLt5 : differentialOrder k U P ≤ (n : ℤ) - 1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left hValLt5 hm0, mul_le_mul_of_nonneg_left hOneLe33 hMBound]
  · have hStrictUpper : P.ord2 U < 0 := lt_of_not_ge (mt (P.order_nonneg_iff_valuation_le_one2 U).1 hU)
    rw [max_eq_left (by omega)] at a2 ⊢
    have hdx := (valuation_derivative_eq_sub_one P hUNeZero (Int.cast_ne_zero.2 hStrictUpper.ne)).2
    change differentialOrder k U P = _ at hdx
    rw [hdx] at a1
    nlinarith [mul_nonneg hMBound a2, mul_nonneg hm0 (show (0 : ℤ) ≤ 1 - P.ord2 U by omega)]

end Local

namespace Datum3

variable {g d : ℕ} {X : Datum3 g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

omit [Fintype α] in
private theorem chartX_algebraMap (f : Fin 3 → X.K) :
    chartX (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (chartX f) := by
  simp [chartX]

omit [Fintype α] in
private theorem chartY_algebraMap (f : Fin 3 → X.K) :
    chartY (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (chartY f) := by
  simp [chartY]

private theorem eval_base_change (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.closure2))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [(monomial j).map_add, Polynomial.map_add, map_add, map_add, hp, hq]
      exact (map_add _ _ _).symm
    | monomial i b =>
      simp [← IsScalarTower.algebraMap_apply]

private theorem IsFourCanonicalChart.plane_model_separating_and_degree_bound (h : X.IsFourCanonicalChart e la G) :
    IsPlaneModel (algebraMap X.K X.L (chartX (evalLinearTriple e la))) (algebraMap X.K X.L (chartY (evalLinearTriple e la)))
      (G.map (mapRingHom (algebraMap X.F X.closure2))) ∧
    IsSeparatingElement X.closure2 (algebraMap X.K X.L (chartX (evalLinearTriple e la))) ∧
    TotalDegreeLE (G.map (mapRingHom (algebraMap X.F X.closure2))).natDegree
      (G.map (mapRingHom (algebraMap X.F X.closure2))) := by
  have h' : IsSeparatingPlaneChart _ _ _ := h
  have h1 := h'.importedPlaneHeightTheorem
  have h2 := h'.is_separating_parameter2
  rw [chartX_algebraMap, chartY_algebraMap] at h1
  rw [chartX_algebraMap] at h2
  exact ⟨h1, h2, h'.isDeg⟩

theorem IsFourCanonicalChart.exists_pluricanonical_numerator (hg : 2 ≤ g) (h : X.IsFourCanonicalChart e la G) {k : ℕ} (hk : 0 < k) {s : X.K}
    (hs : s ∈ X.indexedComponent k) :
    ∃ N, X.PluricanonicalNumerator (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) G k s N := by
  have : CharZero X.closure2 := charZero_of_injective_algebraMap (algebraMap X.F X.closure2).injective
  obtain ⟨hLabelBound, hsep, hd⟩ := h.plane_model_separating_and_degree_bound
  obtain ⟨-, hGNonneg, hD0⟩ := h.ne_zero_of_ne_zero
  set u := chartX (evalLinearTriple e la)
  set v := chartY (evalLinearTriple e la)
  set n := 8 * g - 8
  have hinj : Function.Injective (mapRingHom (algebraMap X.F X.closure2)) :=
    Polynomial.map_injective _ (algebraMap X.F X.closure2).injective
  have hn : (G.map (mapRingHom (algebraMap X.F X.closure2))).natDegree = n := by
    rw [natDegree_map_eq_of_injective hinj, h.natDegree_eq3 hg]
  have hyEq3 : aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v)
      (derivative (G.map (mapRingHom (algebraMap X.F X.closure2)))) =
      algebraMap X.K X.L (aevalAeval u v (derivative G)) := by
    rw [derivative_map, eval_base_change]
  have hTranscendental2 := separating_of_transcendental_map X.closure2 X.L X.transcendental
  have hdu := differential_base_change X.closure2 X.L X.transcendental u
  have hh := (pluricanonical_change_parameter hTranscendental2 hsep k _).1 (mem_descended_pluricanonical_space.1 hs)
  have hw := mul_derivative_pow_mem_pole_space hLabelBound hsep hd (by rw [hyEq3]; exact (_root_.map_ne_zero _).2 hGNonneg) hk hh
  obtain ⟨q, hq, hqBound, hqBound2⟩ := hLabelBound.exists_reduced_derivative_numerator hd hsep hw
  rw [hn] at hqBound hqBound2
  have hUpper13 : 1 ≤ k * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk.ne' (by omega))
  obtain ⟨N, hN, hNe⟩ := hLabelBound.exists_coeffs_over_base_field (F := X.F) hq
    (w := s * aevalAeval u v (derivative G) ^ (k * n) / derivativeWrt X.F X.x u ^ k) (by
      obtain ⟨j, hj⟩ : ∃ j, k * n = j + 1 := ⟨k * n - 1, by omega⟩
      rw [← hqBound2, hyEq3, hj, Nat.add_sub_cancel, map_div₀, map_mul, map_pow, map_pow, hdu, pow_succ]
      ring)
  refine ⟨N, ⟨?_, ?_, ?_⟩⟩
  · rw [← hN, degree_map_eq_of_injective hinj, hn] at hq
    exact hq
  · refine (TotalDegreeLE.of_map_injective4 (algebraMap X.F X.closure2).injective (hN ▸ hqBound)).mono ?_
    have hn1 : 1 ≤ n := by omega
    zify [hn1, hUpper13, le_add_left hn1]
    nlinarith
  · rw [hNe, div_mul_cancel₀ _ (pow_ne_zero _ hD0)]

private theorem IsFourCanonicalChart.order_bound_of_numerator_at_good_place (h : X.IsFourCanonicalChart e la G) {k : ℕ} {s : X.K} {N : X.F[X][Y]}
    (hN : X.PluricanonicalNumerator (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) G k s N) (hs : s ≠ 0)
    {P : Place2 X.closure2 X.L}
    (hP : IsRegularChartAt (algebraMap X.K X.L (chartX (evalLinearTriple e la))) (algebraMap X.K X.L (chartY (evalLinearTriple e la)))
      (G.map (mapRingHom (algebraMap X.F X.closure2))) P) :
    0 ≤ P.ord2 (algebraMap X.K X.L s) + k * differentialOrder X.closure2 (algebraMap X.K X.L X.x) P := by
  obtain ⟨hLabelBound, hsep, -⟩ := h.plane_model_separating_and_degree_bound
  have hTranscendental2 := separating_of_transcendental_map X.closure2 X.L X.transcendental
  have e1 := congrArg (algebraMap X.K X.L) hN.eq
  simp only [map_mul, map_pow] at e1
  rw [differential_base_change X.closure2 X.L X.transcendental, ← eval_base_change, ← eval_base_change,
    ← derivative_map] at e1
  set degreeFactor3 := aevalAeval (algebraMap X.K X.L (chartX (evalLinearTriple e la)))
    (algebraMap X.K X.L (chartY (evalLinearTriple e la))) (derivative (G.map (mapRingHom (algebraMap X.F X.closure2))))
  have hP2 : P.1 degreeFactor3 = 1 := hP.2
  have hyEq3 : P.ord2 degreeFactor3 = 0 := by simp [Place2.ord2, hP2]
  have hGZero5 : degreeFactor3 ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hP2
    exact zero_ne_one hP2
  have hr : algebraMap X.K X.L s * degreeFactor3 ^ (k * (8 * g - 8)) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).2 hs) (pow_ne_zero _ hGZero5)
  rw [← e1] at hr
  have o := congrArg P.ord2 e1
  rw [P.order_mul3 (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr), P.order_mul3 ((_root_.map_ne_zero _).2 hs)
    (pow_ne_zero _ hGZero5), ← zpow_natCast, P.order_zpow2, ← zpow_natCast, P.order_zpow2, hyEq3] at o
  have hOpenInter := (P.order_nonneg_iff_valuation_le_one2 _).2 (valuation_aevalAeval_le_one P hP.1
    (valuation_root_le_one_of_monic P hLabelBound.monic hLabelBound.aeval_eq_zero hP.1)
    (N.map (mapRingHom (algebraMap X.F X.closure2))))
  have hU := IsRegularChartAt.differentialOrder_eq_zero hP hLabelBound.monic hLabelBound.aeval_eq_zero hLabelBound.heightBound22
  have hAdd2 := congrArg (· P) (differentialDivisor_change hTranscendental2 hsep)
  simp only [Finsupp.coe_add, Pi.add_apply, principal_divisor_apply, differentialDivisor_apply hTranscendental2, differentialDivisor_apply hsep, hU] at hAdd2
  have hD : P.ord2 (derivativeWrt X.closure2 (algebraMap X.K X.L X.x) (algebraMap X.K X.L (chartX (evalLinearTriple e la)))) =
      -differentialOrder X.closure2 (algebraMap X.K X.L X.x) P := by omega
  rw [hD] at o
  linarith

theorem mem_of_covering_chart_numerators (h : X.IsFourCanonicalChart e la G) (h' : X.IsFourCanonicalChart e la' G')
    (hcov : X.IsChartPairCover e la la' G G') {k : ℕ} {s : X.K} {N N' : X.F[X][Y]}
    (hN : X.PluricanonicalNumerator (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) G k s N)
    (hN' : X.PluricanonicalNumerator (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) G' k s N') : s ∈ X.indexedComponent k := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact zero_mem _
  have hTranscendental2 := separating_of_transcendental_map X.closure2 X.L X.transcendental
  rw [mem_descended_pluricanonical_space, pluricanonicalSpace, mem_riemann_roch_iff_effective ((_root_.map_ne_zero _).2 hs), Finsupp.le_def]
  intro P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul,
    principal_divisor_apply, differentialDivisor_apply hTranscendental2]
  rcases hcov P with hP | hP
  · exact h.order_bound_of_numerator_at_good_place hN hs hP
  · exact h'.order_bound_of_numerator_at_good_place hN' hs hP

omit [Fintype α] in
theorem exists_smul_of_preserves_four_space (hg : 2 ≤ g) (he : Submodule.span X.F (Set.range e) = X.indexedComponent 4) {s₀ s : X.K}
    (hs₀ : s₀ ≠ 0) (h : ∀ a, s * (e a / s₀) ∈ X.indexedComponent 4) : ∃ t : X.F, s = t • s₀ := by
  have hSpan := span_basis_eq_pluricanonical (k := X.closure2) (L := X.L) X.transcendental he
  have hdeg : 2 * (genus2 X.closure2 X.L : ℤ) ≤ X.fourCanonicalDivisor.degree := by
    rw [four_canonical_degree hg, X.genusEq]
    omega
  set f := s / s₀
  have hMulEvalBound : s = f * s₀ := (div_mul_cancel₀ s hs₀).symm
  have hUpperEstimate (P : Place2 X.closure2 X.L) : 0 ≤ P.ord2 (algebraMap X.K X.L f) := by
    rcases eq_or_ne f 0 with hf | hf
    · simp [hf, Place2.ord2]
    obtain ⟨ε, hε, hε0, hEpsilonAux2⟩ := exists_section_attaining_orders hdeg {P}
    have hSingleton := hEpsilonAux2 P (Finset.mem_singleton_self P)
    obtain ⟨a, ha⟩ : ∃ a, algebraMap X.K X.L (e a) ∉ combinedStageValue (X.fourCanonicalDivisor - point2 P) := by
      by_contra! imported_bound_spec
      have hle : combinedStageValue X.fourCanonicalDivisor ≤ combinedStageValue (X.fourCanonicalDivisor - point2 P) := by
        change pluricanonicalSpace _ _ 4 ≤ _
        rw [← hSpan]
        exact Submodule.span_le.2 (Set.range_subset_iff.2 imported_bound_spec)
      have := Finsupp.le_def.1 ((mem_riemann_roch_iff_effective hε0).1 (hle hε)) P
      simp [principal_divisor_apply, hSingleton] at this
    have hmem : algebraMap X.K X.L (e a) ∈ combinedStageValue X.fourCanonicalDivisor := by
      change _ ∈ pluricanonicalSpace _ _ 4
      rw [← hSpan]
      exact Submodule.subset_span ⟨a, rfl⟩
    have hMapNeZero2 : algebraMap X.K X.L (e a) ≠ 0 := fun h0 => ha (h0 ▸ zero_mem _)
    have heProp : P.ord2 (algebraMap X.K X.L (e a)) ≤ -X.fourCanonicalDivisor P := by
      by_contra! hlt
      apply ha
      rw [mem_riemann_roch_iff_effective hMapNeZero2, Finsupp.le_def]
      intro Q
      have := Finsupp.le_def.1 ((mem_riemann_roch_iff_effective hMapNeZero2).1 hmem) Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          principal_divisor_apply, Finsupp.single_eq_same] at this ⊢
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          principal_divisor_apply] at this ⊢
        have hPoint4 : (point2 P) Q = 0 := Finsupp.single_eq_of_ne hQ
        omega
    have hProdBound : algebraMap X.K X.L (f * e a) ∈ combinedStageValue X.fourCanonicalDivisor := by
      have := h a
      rw [show s * (e a / s₀) = f * e a by ring] at this
      exact this
    have hfAux2 : algebraMap X.K X.L f ≠ 0 := (_root_.map_ne_zero _).2 hf
    rw [map_mul] at hProdBound
    have := Finsupp.le_def.1 ((mem_riemann_roch_iff_effective (mul_ne_zero hfAux2 hMapNeZero2)).1 hProdBound) P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, principal_divisor_apply,
      P.order_mul3 hfAux2 hMapNeZero2] at this
    omega
  have hWeightEq : principalDivisorOfFunction X.closure2 (algebraMap X.K X.L f) = 0 :=
    (divisor_eq_of_le_of_degree_ge (Finsupp.le_def.2 fun P => by simpa [principal_divisor_apply] using hUpperEstimate P)
      (by rw [degree_principal_divisor]; simp)).symm
  obtain ⟨c, hc⟩ := principal_divisor_eq_zero_iff.1 hWeightEq
  have hmem : f ∈ Submodule.span X.F (Set.range fun _ : Unit => (1 : X.K)) := by
    refine mem_span_of_base_change (k := X.closure2) (L := X.L) ?_
    have hc1 : algebraMap X.closure2 X.L c = c • algebraMap X.K X.L 1 := by
      rw [map_one, Algebra.algebraMap_eq_smul_one]
    rw [← hc, hc1]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_range_self (f := fun _ : Unit => algebraMap X.K X.L 1) ()))
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, by rw [hMulEvalBound, ← ht, smul_one_mul]⟩

end Datum3

end ArithmeticCore.FrobeniusProjectiveFiltration
