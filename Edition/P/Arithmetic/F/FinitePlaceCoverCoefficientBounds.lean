/- Reading edition
Proves finite-place integrality of coefficients in low-degree representations and extends
the bound to data obtained from a cover certificate.
-/

module
public import P.Arithmetic.C.CoverCertificateArithmeticValidity
public import P.Arithmetic.G.GoodReductionOfSelectedChartPairs
public import P.Arithmetic.N.NumberFieldHeightsAndLocalBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

private theorem coeff_mem_of_map_eq_integral_poly {g d : ℕ} {X : Datum3 g d} {l : HeightOneSpectrum (𝓞 X.F)}
    (r : GoodReductionWithPrimitiveCoord X.K X.closure2 X.L l) {p : X.F[X]} {q : r.reduction.baseValuationSubring[X]}
    (hpq : q.map (algebraMap _ X.closure2) = p.map (algebraMap X.F X.closure2)) (i : ℕ) :
    algebraMap X.F X.L (p.coeff i) ∈ r.reduction.W := by
  have h := congrArg (fun t => t.coeff i) hpq
  simp only [coeff_map] at h
  rw [IsScalarTower.algebraMap_apply X.F X.closure2 X.L, ← h]
  exact ValuationSubring.mem_comap.1 (q.coeff i).2

private theorem aeval_mem_of_coeff_mem2 {g d : ℕ} {X : Datum3 g d} {W : ValuationSubring X.L} {x : X.K}
    (hx : algebraMap X.K X.L x ∈ W) {p : X.F[X]} (hp : ∀ i, algebraMap X.F X.L (p.coeff i) ∈ W) :
    algebraMap X.K X.L (aeval x p) ∈ W := by
  rw [aeval_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  exact mul_mem (hp i) (pow_mem hx _)

private theorem div_mem_of_valuation_eq_one {L : Type} [Field L] (W : ValuationSubring L) {a b : L} (ha : a ∈ W)
    (hb : W.valuation b = 1) : a / b ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rw [map_div₀, hb, div_one]
  exact ha

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e}
  {f : WeightedBasisIndex s.σ.g → X.K} {b : ChartBranchData s X.F} {P : RationalEquationData X.F} {J : ℝ} (he : X.IsIntegralSpanningBasis J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem IsLowDegreeRep.finite_place_le_one {N : X.F[X][Y]} {u : X.K} (h : C.IsLowDegreeRep (C.pair l).1 N u)
    (hu : algebraMap X.K X.L u ∈ (X.place l hl).reduction.W) : ∀ z ∈ bivariateCoeffSet N, FinitePlace.mk l z ≤ 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [mk_le_one_iff_valuation_le_one]
  by_cases hN : N = 0
  · simp [hN]
  have hg := C.selected_frame_good_reduction he hl
  have hIndexWeightEq : N.natDegree < (C.eventual_base_mem (.inl (C.pair l).1)).degree3 := by
    rw [C.line_frame_degree_eq, WeightedBasisSetup.lineDegree, Sum.elim_inl, mul_one]
    exact (natDegree_lt_iff_degree_lt hN).2 h.degree_lt
  have hmem : aevalAeval (C.eventual_base_mem (.inl (C.pair l).1)).T (C.chartY3 (C.pair l).1) N ∈
      (X.place l hl).reduction.W.comap (algebraMap X.K X.L) := by
    change algebraMap X.K X.L (aevalAeval (C.chartX3 (C.pair l).1) (C.chartY3 (C.pair l).1) N) ∈
      (X.place l hl).reduction.W
    rw [h.eq]
    exact hu
  exact hg.hCoeffsMem4 N hIndexWeightEq hmem j i

theorem IsCoverCertificate.finite_place_le_one (h : C.IsCoverCertificate (C.pair l).1 (C.pair l).2 P) (hb : C.CompatibleBranchData f b)
    (hf : ∀ i, f i ∈ X.levelLattice l hl i.1.1) (hU : FinitePlace.mk l b.U ≤ 1) :
    ∀ z ∈ P.selectiveStack b (C.pair l).1 s.coverExponent, FinitePlace.mk l z ≤ 1 := by
  obtain ⟨e', G, G', heBound2, hG, -, -⟩ := C.agreeOn l hl
  have hr := C.chart_reduction_of_separating_plane_chart he hl (C.pair l).1 heBound2 hG
  have hp := C.selected_pair_has_good_reduction he hl
  obtain ⟨m, n, hm, hmn, hmm, hnn⟩ := hp.coprime
  have key : ∀ z : X.F, algebraMap X.F X.L z ∈ (X.place l hl).reduction.W → FinitePlace.mk l z ≤ 1 :=
    fun z hz => (mk_le_one_iff_valuation_le_one l z).2 (((X.place l hl).liesOver z).1 hz)
  have hIntegral42 : algebraMap X.K X.L (C.chartDerivative2 (C.pair l).1) ∈ (X.place l hl).reduction.W :=
    (ValuationSubring.valuation_le_one_iff _ _).1 hr.hValOne14.le
  have hX : algebraMap X.K X.L (C.chartX3 (C.pair l).1) ∈ (X.place l hl).reduction.W := hr.isPrimitive.mem
  have hMapPowN : (n ^ s.coverExponent).map (algebraMap _ X.closure2) = P.n.map (algebraMap X.F X.closure2) := by
    rw [h.n_eq, Polynomial.map_pow, Polynomial.map_pow, hnn]
  have hMapPowM : (m ^ s.coverExponent).map (algebraMap _ X.closure2) =
      (P.normalizedConstantCoeff ^ s.coverExponent).map (algebraMap X.F X.closure2) := by
    rw [h.normalized_constant_coeff_eq, Polynomial.map_pow, Polynomial.map_pow, hmm]
  have hn := coeff_mem_of_map_eq_integral_poly (X.place l hl) hMapPowN
  have hpn := coeff_mem_of_map_eq_integral_poly (X.place l hl) hMapPowM
  have hDivBound (j : Fin 3) : algebraMap X.K X.L (C.coordinateRatio4 (C.pair l).1 (C.pair l).2 j * C.chartDerivative2 (C.pair l).1) ∈
      (X.place l hl).reduction.W := by
    rw [map_mul]
    exact mul_mem (hp.ratio_mem j) hIntegral42
  intro z hz
  simp only [RationalEquationData.selectiveStack, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
  · exact hU
  · obtain ⟨⟨i, j⟩, rfl⟩ := hz
    rw [hb.equation2]
    exact key _ (hr.coeff_mem j i)
  · exact h.num.finite_place_le_one he hl (hDivBound 1) z hz
  · exact h.den.finite_place_le_one he hl (hDivBound 0) z hz
  · refine h.polar.finite_place_le_one he hl ?_ z hz
    rw [map_div₀]
    refine div_mem_of_valuation_eq_one _ (aeval_mem_of_coeff_mem2 hX hn) ?_
    rw [map_pow, map_pow, hr.hValOne14, one_pow]
  · refine h.wronskian.finite_place_le_one he hl ?_ z hz
    rw [map_div₀]
    refine div_mem_of_valuation_eq_one _ ?_ ?_
    · rw [map_mul, map_mul]
      exact mul_mem (aeval_mem_of_coeff_mem2 hX hn) (aeval_mem_of_coeff_mem2 hX hpn)
    · rw [operator_eval_eq C _ _ h.num h.den]
      simp only [map_mul, map_pow]
      rw [hr.hValOne14, hp.hReductionOne, hp.valuation_differential_eq_exp_divisor]
      simp
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hn i)
  · obtain ⟨i, rfl⟩ := hz
    have hd : (m ^ s.coverExponent).map (algebraMap _ X.closure2) ∣
        1 - P.a.map (algebraMap X.F X.closure2) * (n ^ s.coverExponent).map (algebraMap _ X.closure2) := by
      rw [hMapPowM, hMapPowN]
      simpa [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd (algebraMap X.F X.closure2) h.hCoeffDvd2
    have hIndexWeightEq : (P.a.map (algebraMap X.F X.closure2)).degree < ((m ^ s.coverExponent).map (algebraMap _ X.closure2)).degree := by
      rw [hMapPowM, degree_map, degree_map]
      exact h.degree_lt
    obtain ⟨c, hc⟩ := coeff_modular_inverse_mem_range (algebraMap _ X.closure2) (hm.pow _) hmn.pow hIndexWeightEq hd i
    rw [coeff_map] at hc
    apply key
    rw [IsScalarTower.algebraMap_apply X.F X.closure2 X.L, ← hc]
    exact ValuationSubring.mem_comap.1 c.2
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hpn i)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hz
    rw [hb.equation2]
    have hReductionBound := C.mod_by_monic_represents_eval (C.pair l).1 (b.chartNumerator (C.pair l).1 (s.basis i))
    refine key _ ((hr.exists_tangentFrame_of_chart_finrank.integral_section_iff_coeffs_integral X.transcendental (X.place l hl).isPrimitive
      hr.isPrimitive (y := C.chartDerivative2 (C.pair l).1 ^ (i.1.1 * s.σ.chartDegree2)) ?_ (hf i).1 hReductionBound.degree_lt ?_).1 (hf i) k j)
    · rw [map_pow, map_pow, hr.hValOne14, one_pow]
    · rw [hReductionBound.eq, hb.chartNumerator]

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
