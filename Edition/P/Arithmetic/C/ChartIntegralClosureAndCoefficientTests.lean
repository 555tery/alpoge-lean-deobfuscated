/- Reading edition
Identifies the two chart rings with integral closures and uses valuation bounds on
normalized differential expressions to characterize integrality of coefficients.
-/

import P.Arithmetic.C.ChartIntegralityAndTraceBounds

namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
namespace ChartIntegrality
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m k : ℕ} {Q : Fin m → Place2 K L} {d : Derivation K L L}
  {Δ : ChartFamily K L m} {W : ValuationSubring K}

theorem chart_ring_le_integral_closure {R : Subring K} (g : Δ.Good R Q d k) (b : Bool) : Δ.ring R b ≤ hScaleBound10 R (Δ.φ b) :=
  gen_le_iff.2 ⟨fun _ => algebra_map_mem_integral_closure, by rintro _ ⟨i, rfl⟩; exact g.integral b i⟩

theorem eval_h_mem_chart_ring {R : Subring K} (g : Δ.Good R Q d k) {b : Bool} {c : GaussianRayAgreement K L m} (hc : c ∈ Δ.toImportedCharts b) :
    c.val c.h ∈ Δ.ring R b := by
  obtain ⟨e, cg, hz, -⟩ := g.chart2 b c hc
  exact aeval_aeval_mem_of_coeff_mem (fun _ => algebraMap_mem_gen) (e ▸ (g.mem b).2) hz fun i j => (cg.coeff i j).2

theorem exists_imported_chart_ring_subset (g : Δ.Good W.toSubring Q d k) {U : ValuationSubring L} (hU : LiesOver3 W U) {b : Bool}
    (hb : Δ.φ b ∈ U) : ∃ c ∈ Δ.toImportedCharts b, ∀ x ∈ c.ring W.toSubring, x ∈ U := by
  have le : ∀ x ∈ Δ.ring W.toSubring b, x ∈ U := fun x hx => mem_valuation_subring_of_mem_closure hU hb (chart_ring_le_integral_closure g b hx)
  obtain ⟨β, hβ, e⟩ := g.cover b
  have : ∃ c ∈ Δ.toImportedCharts b, 1 ≤ U.valuation (c.val c.h) := by
    by_contra! c
    have := U.valuation.map_sum_lt one_ne_zero (s := Δ.toImportedCharts b) (f := fun c => β c * c.val c.h) fun i hi => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (le _ (hβ i)))).trans_lt (c i hi)
    simp [e] at this
  obtain ⟨c, hc, h⟩ := this
  obtain ⟨e, -, hz, -⟩ := g.chart2 b c hc
  refine ⟨c, hc, fun x hx => (gen_le_iff (C := U.toSubring)).2 ⟨fun a ha => (hU a).2 ha, ?_⟩ hx⟩
  rintro _ (rfl | rfl | rfl)
  · exact e ▸ hb
  · exact le _ hz
  · exact (U.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)

theorem log_div_mem_of_log_deriv_div_mem {c : GaussianRayAgreement K L m} (g : c.Good W.toSubring Q) (h0 : c.val (derivative c.G) ≠ 0)
    {U : ValuationSubring L} (le : ∀ x ∈ c.ring W.toSubring, x ∈ U) {t : L} (ht : ∀ v, d v / v / t ∈ U) :
    c.chartRatio Q d / t ∈ U := by
  have hφ : c.φ ∈ c.ring W.toSubring := mem_gen_of_mem (by simp)
  have hz : c.z ∈ c.ring W.toSubring := mem_gen_of_mem (by simp)
  have key : ∀ v, d v / t = d v / v / t * v := fun v => by
    rcases eq_or_ne v 0 with rfl | h
    · simp
    · field_simp
  have ht' : ∀ v ∈ U, d v / t ∈ U := fun v hWitness => key v ▸ mul_mem (ht v) hWitness
  rcases hm : c.points9 with _ | j
  · have e : c.chartRatio Q d = d c.φ / c.val (derivative c.G) := by simp [GaussianRayAgreement.chartRatio, GaussianRayAgreement.residualTerm, hm]
    have r := derivation_aeval_aeval d c.φ c.z c.G
    change d (c.val _) = c.val _ * _ + c.val _ * _ at r
    rw [g.root, map_zero] at r
    have G := fun i j => (g.coeff i j).1
    have v : ∀ p : K[X][Y], (∀ i j, (p.coeff i).coeff j ∈ W.toSubring) → c.val p ∈ U := fun p hp =>
      le _ (aeval_aeval_mem_of_coeff_mem (fun _ => algebraMap_mem_gen) hφ hz hp)
    rw [e]
    obtain ⟨p, rfl | rfl | rfl, p0, -, hp⟩ := g.nodal
    · have : d c.φ / c.val (derivative c.G) = -(c.val (coeffDerivative5 c.G))⁻¹ * d c.z := by
        field_simp
        linear_combination -r
      rw [this, mul_div_assoc]
      exact mul_mem (neg_mem (le _ hp)) (ht' _ (le _ hz))
    · rw [div_right_comm, div_eq_mul_inv]
      exact mul_mem (ht' _ (le _ hφ)) (le _ hp)
    · have H : c.val (hessianDet c.G) = c.val (coeffDerivative5 (coeffDerivative5 c.G)) * c.val (derivative (derivative c.G)) -
          c.val (coeffDerivative5 (derivative c.G)) ^ 2 := by simp only [GaussianRayAgreement.val, hessianDet, map_sub, map_mul, map_pow]
      have r1 := derivation_aeval_aeval d c.φ c.z (coeffDerivative5 c.G)
      have r2 := derivation_aeval_aeval d c.φ c.z (derivative c.G)
      rw [derivative_partial_x_comm] at r1
      change d (c.val _) = c.val _ * _ + c.val _ * _ at r1 r2
      have hDist7 : d c.z = -(c.val (coeffDerivative5 c.G) * d c.φ) / c.val (derivative c.G) := by
        field_simp
        linear_combination -r
      refine mem_valuation_subring_of_hessian_eq U (A := c.val (coeffDerivative5 c.G)) (v _ (partial_x_coeff_mem (partial_x_coeff_mem G))) (v _ (partial_x_coeff_mem (derivative_coeff_mem2 G)))
        (v _ (derivative_coeff_mem2 (derivative_coeff_mem2 G))) (ht (c.val (coeffDerivative5 c.G))) (ht (c.val (derivative c.G))) (H ▸ p0) (H ▸ le _ hp) h0 ?_ ?_
      · rw [← key, r1, hDist7, div_eq_mul_inv _ t, div_eq_mul_inv _ t]; generalize t⁻¹ = s; field_simp; ring
      · rw [← key, r2, hDist7, div_eq_mul_inv _ t, div_eq_mul_inv _ t]; generalize t⁻¹ = s; field_simp; ring
  · have e : d (c.residualTerm Q) = d c.φ := by simp [GaussianRayAgreement.residualTerm, hm]
    have : c.chartRatio Q d / t = (c.val (derivative c.G))⁻¹ * (d (c.residualTerm Q) / c.residualTerm Q / t) := by
      rw [GaussianRayAgreement.chartRatio, e]; ring
    exact this ▸ mul_mem (le _ (g.point     j hm).1.2.2) (ht _)

theorem marked_value_mem_chart_ring {R : Subring K} {c : GaussianRayAgreement K L m} (g : c.Good R Q) : c.residualTerm Q ∈ c.ring R := by
  rcases hm : c.points9 with _ | j
  · simp [GaussianRayAgreement.residualTerm, hm]
  · simp only [GaussianRayAgreement.residualTerm, hm, Option.elim]
    exact sub_mem (mem_gen_of_mem (by simp)) (algebraMap_mem_gen ((g.point j hm).2.1 _ (by simp)).2)

theorem chart_parameter_transcendental {R : Subring K} (g : Δ.Good R Q d k) (b : Bool) : Transcendental K (Δ.φ b) := by
  cases b
  · exact g.tr
  · exact fun c => g.tr (IsAlgebraic.inv_iff.1 c)

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L]

theorem coeff_mem_of_mul_mem_of_unit_coeff (h : HypGroupLaws) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hφ : Transcendental K φ) {D p : K[X]} {i : ℕ}
    (hi : IsSubringUnit W.toSubring (D.coeff i)) (hp : ∀ n, (D * p).coeff n ∈ W) (n : ℕ) : p.coeff n ∈ W := by
  obtain ⟨V, hV⟩ := (h.closure K L W hW φ hφ).2.1
  obtain ⟨-, h1, -, h2⟩ := (h.basic K L W hW).2.2.1 V
  have h3 := (h2 φ hV).2
  obtain ⟨a, ha⟩ := h1 (aeval φ D)
  have D_one_pos : aeval φ D ≠ 0 := fun e => hi.1 (by
    rw [transcendental_iff_injective.1 hφ (e.trans (map_zero _).symm), coeff_zero])
  have a0 : algebraMap K L a ≠ 0 := fun e => D_one_pos (by simpa [e] using ha)
  have v0 := (map_ne_zero V.V.valuation).2 a0
  have h4 := (h3 (C a⁻¹ * D)).1 (by
    rw [map_mul, aeval_C, ← V.V.valuation_le_one_iff, map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀ v0]) i
  have h5 : a⁻¹ ∈ W := by
    have := mul_mem h4 (show _ ∈ W from hi.2.2)
    rwa [coeff_C_mul, mul_inv_cancel_right₀ hi.1] at this
  have h6 : (aeval φ D)⁻¹ ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_inv₀, ha, ← map_inv₀, ← map_inv₀, V.V.valuation_le_one_iff]
    exact (V.above _).2 h5
  have := mul_mem h6 ((h3 _).2 hp)
  rw [map_mul, inv_mul_cancel_left₀ D_one_pos] at this
  exact (h3 _).1 this n

theorem chart_ring_eq_integral_closure (h : HypGroupLaws) (hW : ∀ q : ℚ, (q : K) ∈ W) (g : Δ.Good W.toSubring Q d k) (b : Bool) :
    Δ.ring W.toSubring b = hScaleBound10 W.toSubring (Δ.φ b) := by
  have le := chart_ring_le_integral_closure g b
  refine le_antisymm le fun y hy => ?_
  have tr := chart_parameter_transcendental g b
  have := finite_dimensional_over_parameter tr
  have T := (h.closure K L W hW _ tr).2.2.2.2.2.1
  have T' : ∀ x ∈ hScaleBound10 W.toSubring (Δ.φ b), (Algebra.trace K⟮Δ.φ b⟯ L x : L) ∈ Δ.ring W.toSubring b := fun x hx => by
    obtain ⟨p, hp, hp'⟩ := T x hx
    rw [hp]
    exact aeval_mem_of_coeff_mem (R := W.toSubring) (fun _ => algebraMap_mem_gen) (g.mem b).2 hp'
  obtain ⟨β, p, i, hβ, hp, hi⟩ := g.discr b
  have hD := det_trace_mul_mem_of_trace_mem tr _ β p hβ hp (fun e => hi.1 (by rw [e, coeff_zero]))
    (fun a a' => by rw [← hp a a']; exact T' _ (le (mul_mem (hβ a) (hβ a')))) y fun a => T' _ (mul_mem hy (le (hβ a)))
  obtain ⟨a, -, a0, ha⟩ := exists_nonzero_scalar_mul_mem_gen W (g.normal b (integral_closure_mono le_top hy))
  obtain ⟨γ, hγ, e⟩ := g.cover b
  refine mem_of_sum_mul_eq_one_of_pow_mul _ _ γ (fun c => c.val c.h) hγ (fun c => eval_h_mem_chart_ring g) e fun c hc => ?_
  obtain ⟨coord12, cg, hz, he, -⟩ := g.chart2 b c hc
  obtain ⟨f1, -, f2, hCombined3, -⟩ := h.transfer19 K L m Q _ c cg
  have le' : Δ.ring W.toSubring b ≤ c.ring W.toSubring :=
    gen_le_iff.2 ⟨fun _ => algebraMap_mem_gen, by rintro _ ⟨i, rfl⟩; exact he i⟩
  have hh : c.val c.h ∈ gen W.toSubring {c.φ, c.z} :=
    aeval_aeval_mem_of_coeff_mem (fun _ => algebraMap_mem_gen) (mem_gen_of_mem (by simp)) (mem_gen_of_mem (by simp)) fun i j => (cg.coeff i j).2
  obtain ⟨n, hn⟩ := (hCombined3 _).1 (le' hD)
  obtain ⟨n', hn'⟩ := (hCombined3 _).1 (le' ha)
  obtain ⟨q, dq, hq, eq⟩ := (f2 _).1 (mul_mem (pow_mem hh n') hn)
  obtain ⟨q', hQMem7, -, eq'⟩ := (f2 _).1 (mul_mem (pow_mem hh n) hn')
  have hAlgNe := (_root_.map_ne_zero (algebraMap K L)).2 a0
  have e1 : c.val (C (C a⁻¹) * q') = c.val c.h ^ (n + n') * y := by
    rw [GaussianRayAgreement.val, map_mul, aevalAeval_C, aeval_C, ← GaussianRayAgreement.val, eq', map_inv₀]
    field_simp
    ring
  have e2 : C p.det * (C (C a⁻¹) * q') - q = 0 := by
    refine eq_zero_of_dvd_of_degree_lt ((f1 _).1 ?_) ((degree_sub_le _ _).trans_lt (max_lt ?_ dq))
    · rw [GaussianRayAgreement.val, map_sub, map_mul, aevalAeval_C, ← GaussianRayAgreement.val, ← GaussianRayAgreement.val, e1, eq, coord12]; ring
    · rw [← mul_assoc, ← C_mul, ← smul_eq_C_mul]
      exact (degree_smul_le _ _).trans_lt hQMem7
  refine ⟨n + n', e1 ▸ aeval_aeval_mem_of_coeff_mem (R := W.toSubring) (fun _ => algebraMap_mem_gen) (coord12 ▸ (g.mem b).2) hz fun j => ?_⟩
  refine coeff_mem_of_mul_mem_of_unit_coeff h hW tr hi fun l => ?_
  rw [← coeff_C_mul, sub_eq_zero.1 e2]
  exact hq j l

theorem basis_div_derivative_pow_mem (h : HypGroupLaws) (hW : ∀ q : ℚ, (q : K) ∈ W) (hd : d ≠ 0) (g : Δ.Good W.toSubring Q d k)
    (V : ResidualTranscendentalValuation L W) {x : L} (hx : HasTranscendentalResidue K V.V x) (i : Fin Δ.n) : Δ.e i / d x ^ k ∈ V.V := by
  obtain ⟨b, hb⟩ : ∃ b, Δ.φ b ∈ V.V := (V.V.mem_or_inv_mem Δ.f).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨c, hc, le⟩ := exists_imported_chart_ring_subset g V.above hb
  obtain ⟨-, cg, -, he, u0, hu, -⟩ := g.chart2 b c hc
  have := log_div_mem_of_log_deriv_div_mem cg (h.transfer19 K L m Q _ c cg).2.1 le (h.derive K L W hW d hd V x hx).2.1
  have := mul_mem (mul_mem (le _ (he i)) (le _ hu)) (pow_mem this k)
  obtain ⟨u1, hLeMul3⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ hLeMul3] at this

theorem coeff_mem_of_normalized_sum_mem (h : HypGroupLaws) (hW : ∀ q : ℚ, (q : K) ∈ W) (hd : d ≠ 0) (g : Δ.Good W.toSubring Q d k)
    (a : Fin Δ.n → K) (ha : ∀ V ∈ residualTranscendenceLocus W Δ.f, (∑ i, a i • Δ.e i) / d Δ.f ^ k ∈ V.V) (i : Fin Δ.n) : a i ∈ W := by
  obtain ⟨-, -, -, -, c1, T, -⟩ := h.closure K L W hW _ g.tr
  have e : (∑ i, a i • Δ.e i) / Δ.η = ∑ i, algebraMap K L (a i) * (Δ.e i / Δ.η) := by
    simp only [Finset.sum_div, Algebra.smul_def, mul_div_assoc]
  have hy : (∑ i, a i • Δ.e i) / Δ.η ∈ hScaleBound10 W.toSubring Δ.f := by
    refine (c1 _).2 ⟨e ▸ sum_mem fun i _ => mul_mem (algebra_map_mem_integral_closure trivial) (integral_closure_mono le_top (g.integral false i)),
      fun V hV => ?_⟩
    obtain ⟨c, hc, le⟩ := exists_imported_chart_ring_subset g V.above (b := false) hV.1
    obtain ⟨coord12, cg, -, -, u0, -, hu⟩ := g.chart2 _ c hc
    have d0 := (h.derive K L W hW d hd V _ hV).1
    have : d Δ.f / c.chartRatio Q d ∈ V.V := by
      rw [GaussianRayAgreement.chartRatio, show c.φ = Δ.f from coord12, div_div_cancel₀ d0]
      exact le _ (mul_mem (aeval_aeval_mem_of_coeff_mem (fun _ => algebraMap_mem_gen) (mem_gen_of_mem (by simp)) (mem_gen_of_mem (by simp))
        (derivative_coeff_mem2 fun i j => (cg.coeff i j).1)) (marked_value_mem_chart_ring cg))
    have := mul_mem (mul_mem (ha V hV) (pow_mem this k)) (le _ hu)
    rwa [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero k d0), div_mul_div_cancel₀ (div_ne_zero_iff.1 u0).2] at this
  obtain ⟨γ, p, j, hγ, hp, u0, -, hu⟩ := g.dual
  have hγ' := fun a => chart_ring_le_integral_closure g false (hγ a)
  have T' : ∀ x ∈ hScaleBound10 W.toSubring Δ.f, ∀ p, HasPolynomialTrace Δ.f x p → ∀ n, p.coeff n ∈ W := fun x hx p hp => by
    obtain ⟨q, hq, hq'⟩ := T x hx
    exact eq_of_has_polynomial_trace g.tr hq hp ▸ hq'
  have := det_mul_mem_of_mul_vec_mem W.toSubring (Matrix.of fun a a' => (p a a').coeff (j a')).transpose a
    (fun l l' => T' _ (mul_mem (g.integral false l') (hγ' l)) _ (hp l' l) _) (fun l => by
      have := T' _ (mul_mem hy (hγ' l)) (∑ i, a i • p i l) (by
        rw [HasPolynomialTrace, e, Finset.sum_mul, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower, map_smul, ← hp i l]
        rfl) (j l)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this) i
  rw [Matrix.det_transpose] at this
  have := mul_mem hu (by convert this : (Matrix.of fun a a' => (p a a').coeff (j a')).det * a i ∈ W.toSubring)
  rwa [inv_mul_cancel_left₀ u0] at this

end ChartIntegrality
open ChartIntegrality

theorem chart_closure_and_integrality_test (h : HypGroupLaws) : IntegralClosureAndSpanCriterion := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ hd g
  refine ⟨chart_ring_eq_integral_closure h hW g, fun y => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun V x hx => ?_⟩
    rw [Finset.sum_div]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem ((V.above _).2 (ha i)) (basis_div_derivative_pow_mem h hW hd g V hx i)
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    exact ⟨a, coeff_mem_of_normalized_sum_mem h hW hd g a fun V hV => h2 V _ hV, rfl⟩

end ArithmeticCore.Pipeline
