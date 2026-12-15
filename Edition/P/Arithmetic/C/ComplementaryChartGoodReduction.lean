/- Reading edition
Uses valuation estimates for monic equations and normalized polynomial evaluations to
prove good reduction on one of two charts specified by valid arithmetic data.
-/

module
public import P.Arithmetic.C.ChartBranchRealizationAndFrameValues
public import P.Arithmetic.C.ChartPairArithmeticTables

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

section Valuation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem valuation_algebra_map_le_one6 (Q : Place2 k K) (c : k) : Q.1 (algebraMap k K c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (Q.2.2 c hc).le

private theorem valuation_pow_le_self {Q : Place2 k K} {a : K} (ha : Q.1 a ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    Q.1 (a ^ m) ≤ Q.1 a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [map_pow, pow_succ]
  exact mul_le_of_le_one_left' (pow_le_one' ha m)

private theorem valuation_inv_lt_one_of_one_lt {Q : Place2 k K} {a : K} (ha : 1 < Q.1 a) : Q.1 a⁻¹ < 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine lt_of_not_ge fun hs => ?_
  have h1 := le_mul_of_one_le_left' (b := Q.1 a⁻¹) (a := Q.1 a) hs
  rw [← map_mul, inv_mul_cancel₀ ha0, map_one] at h1
  exact absurd ha (not_lt.2 h1)

private theorem valuation_root_eq_one_of_unit_const (Q : Place2 k K) {n : ℕ} {f : ℕ → K} {t : K}
    (hermitian_pairing_neg_left : f n = 1) (hf : ∀ j ≤ n, Q.1 (f j) ≤ 1) (hfNeZero2 : Q.1 (f 0) = 1)
    (ht : ∑ j ∈ Finset.range (n + 1), f j * t ^ j = 0) : Q.1 t = 1 := by
  have hle : Q.1 t ≤ 1 := by
    refine le_of_not_gt fun hlt => ?_
    have hTNeZero : t ≠ 0 := by
      rintro rfl
      simp at hlt
    have hs := valuation_inv_lt_one_of_one_lt hlt
    have e : ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) = -1 := by
      have h2 := congrArg (· * t⁻¹ ^ n) ht
      simp only [zero_mul, Finset.sum_mul] at h2
      rw [Finset.sum_range_succ, hermitian_pairing_neg_left, one_mul, ← mul_pow, mul_inv_cancel₀ hTNeZero, one_pow] at h2
      have e2 : ∑ j ∈ Finset.range n, f j * t ^ j * t⁻¹ ^ n = ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
        rw [hm, show j + m + 1 - j = m + 1 by omega, show j + m + 1 = j + (m + 1) by ring, pow_add, ← mul_assoc,
          mul_assoc (f j), ← mul_pow, mul_inv_cancel₀ hTNeZero, one_pow, mul_one]
      rw [← e2]
      linear_combination h2
    have hStrict3 : Q.1 (∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [map_mul]
      exact (mul_le_of_le_one_left' (hf j hj.le)).trans_lt ((valuation_pow_le_self hs.le (by omega)).trans_lt hs)
    rw [e, Valuation.map_neg, map_one] at hStrict3
    exact lt_irrefl _ hStrict3
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have e : f 0 = -∑ j ∈ Finset.range n, f (j + 1) * t ^ (j + 1) := by
    rw [Finset.sum_range_succ'] at ht
    simp only [pow_zero, mul_one] at ht
    linear_combination ht
  have h0 : Q.1 (f 0) < 1 := by
    rw [e, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hf (j + 1) (by omega))).trans_lt
      ((valuation_pow_le_self hle (by omega)).trans_lt hlt)
  rw [hfNeZero2] at h0
  exact lt_irrefl _ h0

private theorem rescale_homogeneous_sum_eq_zero {n : ℕ} {f : ℕ → K} {a u W : K} (hu : u ≠ 0) (hW : W ≠ 0)
    (h : ∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j) = 0) :
    ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j = 0 := by
  have e : ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j =
      (∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j)) / (u * W) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [Nat.add_sub_cancel_left, div_pow, mul_pow, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hW) (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hW)))
        (pow_ne_zero _ (mul_ne_zero hu hW))]
    ring
  rw [e, h, zero_div]

private theorem valuation_normalized_sub_coeff_lt_one (Q : Place2 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d - algebraMap k K (p.coeff d)) < 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hi := valuation_inv_lt_one_of_one_lt hx
  have e : aeval x p / x ^ d - algebraMap k K (p.coeff d) =
      ∑ i ∈ Finset.range d, algebraMap k K (p.coeff i) * x⁻¹ ^ (d - i) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ, add_div, Finset.sum_div]
    simp only [Algebra.smul_def]
    rw [mul_div_assoc, div_self (pow_ne_zero _ hx0), mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [hm, show i + m + 1 - i = m + 1 by omega, inv_pow, ← div_eq_mul_inv,
      div_eq_div_iff (pow_ne_zero _ hx0) (pow_ne_zero _ hx0)]
    ring
  rw [e]
  refine Valuation.map_sum_lt _ one_ne_zero fun i hi' => ?_
  have := Finset.mem_range.1 hi'
  rw [map_mul]
  exact (mul_le_of_le_one_left' (valuation_algebra_map_le_one6 Q _)).trans_lt
    ((valuation_pow_le_self hi.le (by omega)).trans_lt hi)

private theorem valuation_normalized_aeval_le_one (Q : Place2 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d) ≤ 1 := by
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d))]
  exact Q.1.map_add_le (valuation_normalized_sub_coeff_lt_one Q hx hp).le (valuation_algebra_map_le_one6 Q _)

private theorem valuation_normalized_aeval_eq_one (Q : Place2 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hc : p.coeff d ≠ 0) : Q.1 (aeval x p / x ^ d) = 1 := by
  have h1 : Q.1 (algebraMap k K (p.coeff d)) = 1 := Q.2.2 _ hc
  have h := (valuation_normalized_sub_coeff_lt_one Q hx hp).trans_eq h1.symm
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d)), Q.1.map_add_eq_of_lt_right h, h1]

end Valuation

private abbrev ChartBranchData.chartTriple2 {s : WeightedBasisSetup} {k : Type} [Field k] [IsAlgClosed k] (b : ChartBranchData s k)
    (C : RectangleRealization b.core) (c : s.σ.Γ) : Fin 3 → C.K :=
  s.σ.chartTriple C.ξ C.υ (RectangleRepresentation.equation2 b.core) (RectangleRepresentation.baseNumerator b.core) c

private theorem plane_degree_pos2 (s : WeightedBasisSetup) : 0 < s.σ.chartDegree2 := by
  have := s.σ.two_le
  unfold RectangleRepresentation.chartDegree2
  omega

variable {s : WeightedBasisSetup} {k : Type} [Field k] [IsAlgClosed k] {b : ChartBranchData s k} {P : RationalEquationData k} {A B : s.σ.Γ}
  {e : ℕ} (h : P.Valid2 b A B e) (C : RectangleRealization b.core)

private theorem exists_common_coordinate_scale (A : s.σ.Γ) : ∃ lam : C.K, lam ≠ 0 ∧ ∀ c j,
    aevalAeval (b.chartX2 C A) (b.chartY2 C A) (b.chartNumerator A (s.σ.s c j)) = b.chartTriple2 C c j * lam := by
  have hpc := C.realizes_atlas_of_plane_model.toIsPlaneAtlas.to_chart_system
  have hD : derivativeWrt k C.ξ (b.chartX2 C A) ≠ 0 := (isSeparating_iff_derivative_ne_zero (b.base_parameter_separating C)).1 (hpc.is_separating_parameter2 A)
  have hg := b.chart_derivative_ne_zero C A
  refine ⟨aevalAeval (b.chartX2 C A) (b.chartY2 C A) (derivative (b.equation2 A)) ^ (4 * s.σ.chartDegree2) /
    derivativeWrt k C.ξ (b.chartX2 C A) ^ 4, div_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hD), fun c j => ?_⟩
  have hWitness := C.realizes_atlas_of_plane_model.value A (s.σ.s c j)
  simp only [RectangleRepresentation.sectionValue3, s.σ.sectionWeight] at hWitness
  have e : b.chartTriple2 C c j = s.σ.chartSectionEval C.ξ C.υ (RectangleRepresentation.equation2 b.core) (RectangleRepresentation.baseNumerator b.core) A 4
      (b.chartNumerator A (s.σ.s c j)) := hWitness
  rw [e, RectangleRepresentation.chartSectionEval, normalizedEval]
  field_simp

private theorem good_reduction_of_scaled_derivative {Q : Place2 k C.K} {z : C.K} (hz : AttainsDivisorBound (((4 : ℕ) : ℤ) • differentialDivisor k C.ξ) z Q)
    (hWitness : Q.1 (scaledPlaneDerivative (b.chartTriple2 C B) (b.equation2 B)) = Q.1 z ^ s.σ.chartDegree2) :
    IsRegularChartAt (b.chartX2 C B) (b.chartY2 C B) (b.equation2 B) Q := by
  refine ((C.realizes_atlas_of_plane_model.chart2 B).nonvanishing_iff_good_reduction Q).1 ?_
  unfold AttainsDivisorBound at hz ⊢
  rw [hWitness, hz, C.realizes_atlas_of_plane_model.natDegree_eq B, ← WithZero.exp_nsmul]
  congr 1

include h

private theorem RationalEquationData.Valid2.scaled_char_poly_sum_eq_zero {w : C.K} (hw : w ≠ 0) :
    ∑ j ∈ Finset.range (s.σ.chartDegree2 + 1), aeval (b.chartX2 C A) (P.χ.coeff j) / (w ^ s.σ.chartDegree2) ^ (s.σ.chartDegree2 - j) *
      (scaledPlaneDerivative (b.chartTriple2 C B) (b.equation2 B) / (b.chartTriple2 C A 0 * w) ^ s.σ.chartDegree2) ^ j = 0 := by
  obtain ⟨lam, hLamBound, hVal2⟩ := exists_common_coordinate_scale C A
  have hpc := C.realizes_atlas_of_plane_model.toIsPlaneAtlas.to_chart_system
  have hp := b.chart_plane_model C A
  have hB0 : b.chartTriple2 C B 0 ≠ 0 := (C.realizes_atlas_of_plane_model.chart2 B).ne_zero_of_ne_zero.1
  have hNonneg : b.chartTriple2 C A 0 ≠ 0 := (C.realizes_atlas_of_plane_model.chart2 A).ne_zero_of_ne_zero.1
  have hu : b.chartX2 C B * aevalAeval (b.chartX2 C A) (b.chartY2 C A) (b.chartNumerator A (s.σ.s B 0)) =
      aevalAeval (b.chartX2 C A) (b.chartY2 C A) (b.chartNumerator A (s.σ.s B 1)) := by
    rw [hVal2, hVal2]
    change b.chartTriple2 C B 1 / b.chartTriple2 C B 0 * _ = _
    field_simp
  have hWitness : b.chartY2 C B * aevalAeval (b.chartX2 C A) (b.chartY2 C A) (b.chartNumerator A (s.σ.s B 0)) =
      aevalAeval (b.chartX2 C A) (b.chartY2 C A) (b.chartNumerator A (s.σ.s B 2)) := by
    rw [hVal2, hVal2]
    change b.chartTriple2 C B 2 / b.chartTriple2 C B 0 * _ = _
    field_simp
  have mem_closure_int : aevalAeval (b.chartX2 C A) (b.chartY2 C A) (s.σ.homogenizedDerivative b.equation2 (b.chartNumerator A) B) =
      aevalAeval (b.chartX2 C A) (b.chartY2 C A) (b.chartNumerator A (s.σ.s B 0)) ^ (s.σ.chartDegree2 - 1) *
        aevalAeval (b.chartX2 C B) (b.chartY2 C B) (derivative (b.equation2 B)) :=
    RectangleRepresentation.aeval_aeval_homogenized_substitution hu hWitness (hpc.isDeg B).derivative2
  obtain ⟨r, hr⟩ := h.eqn
  have e0 : aevalAeval (b.chartX2 C A) (b.chartY2 C A) (b.equation2 A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr] at e0
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, mem_closure_int, hVal2, pow_mul] at e0
  have e1 := rescale_homogeneous_sum_eq_zero (W := w ^ s.σ.chartDegree2) (pow_ne_zero _ (mul_ne_zero hNonneg hLamBound)) (pow_ne_zero _ hw) e0
  refine (congrArg (fun t => ∑ j ∈ Finset.range (s.σ.chartDegree2 + 1), aeval (b.chartX2 C A) (P.χ.coeff j) /
    (w ^ s.σ.chartDegree2) ^ (s.σ.chartDegree2 - j) * t ^ j) ?_).trans e1
  rw [scaledPlaneDerivative, hpc.natDegree_eq B]
  obtain ⟨m, hm⟩ : ∃ m, s.σ.chartDegree2 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (plane_degree_pos2 s)).symm⟩
  rw [hm, Nat.add_sub_cancel]
  field_simp
  ring

theorem RationalEquationData.Valid2.good_reduction_first_chart {Q : Place2 k C.K} (hx : Q.1 (b.chartX2 C A) ≤ 1)
    (hn : Q.1 (aeval (b.chartX2 C A) P.n) = 1) : IsRegularChartAt (b.chartX2 C A) (b.chartY2 C A) (b.equation2 A) Q := by
  have hp := b.chart_plane_model C A
  have hy : Q.1 (b.chartY2 C A) ≤ 1 := valuation_root_le_one_of_monic Q hp.monic hp.aeval_eq_zero hx
  obtain ⟨r, hr⟩ := h.polar
  have e0 : aevalAeval (b.chartX2 C A) (b.chartY2 C A) (b.equation2 A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr, map_sub, map_mul, map_pow, aevalAeval_C, sub_eq_zero] at e0
  refine ⟨hx, le_antisymm (valuation_aevalAeval_le_one Q hx hy _) (not_lt.1 fun hlt => ?_)⟩
  have h1 : Q.1 (aevalAeval (b.chartX2 C A) (b.chartY2 C A) (derivative (b.equation2 A)) ^ s.σ.chartDegree2 *
      aevalAeval (b.chartX2 C A) (b.chartY2 C A) P.leftPoly3) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (valuation_aevalAeval_le_one Q hx hy _)).trans_lt
      ((valuation_pow_le_self hlt.le (plane_degree_pos2 s).ne').trans_lt hlt)
  rw [e0, hn] at h1
  exact lt_irrefl _ h1

theorem RationalEquationData.Valid2.good_reduction_second_of_first_fails (he : 0 < e) {Q : Place2 k C.K}
    (hQ : ¬(Q.1 (b.chartX2 C A) ≤ 1 ∧ Q.1 (aeval (b.chartX2 C A) P.n) = 1)) :
    IsRegularChartAt (b.chartX2 C B) (b.chartY2 C B) (b.equation2 B) Q := by
  have hA := C.realizes_atlas_of_plane_model.chart2 A
  have hNonneg : b.chartTriple2 C A 0 ≠ 0 := hA.ne_zero_of_ne_zero.1
  have hermitian_pairing_neg_left : aeval (b.chartX2 C A) (P.χ.coeff s.σ.chartDegree2) = 1 := by rw [h.equation3.1, map_one]
  by_cases hx : Q.1 (b.chartX2 C A) ≤ 1
  · have hreg : ∀ p : k[X], Q.1 (aeval (b.chartX2 C A) p) ≤ 1 := fun p => by
      simpa only [aevalAeval_C] using valuation_aevalAeval_le_one Q hx hx (Polynomial.C p)
    have hnx : Q.1 (aeval (b.chartX2 C A) P.n) < 1 := lt_of_le_of_ne (hreg _) fun e => hQ ⟨hx, e⟩
    obtain ⟨r, hr⟩ := h.hCoeffDvd2
    have e1 := congrArg (aeval (b.chartX2 C A)) hr
    rw [map_sub, map_one, map_mul, map_mul, map_pow] at e1
    have hv1 : Q.1 (1 - aeval (b.chartX2 C A) P.a * aeval (b.chartX2 C A) P.n) = 1 :=
      Q.1.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (hreg _)).trans_lt hnx)
    have hNotDvd : Q.1 (aeval (b.chartX2 C A) P.normalizedConstantCoeff) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [e1, map_mul] at hv1
      have h2 : Q.1 (aeval (b.chartX2 C A) P.normalizedConstantCoeff ^ e) * Q.1 (aeval (b.chartX2 C A) r) < 1 :=
        (mul_le_of_le_one_right' (hreg _)).trans_lt ((valuation_pow_le_self hlt.le he.ne').trans_lt hlt)
      rw [hv1] at h2
      exact lt_irrefl _ h2
    have h0 : Q.1 (aeval (b.chartX2 C A) (P.χ.coeff 0)) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [RationalEquationData.normalizedConstantCoeff, map_mul, aeval_C, map_mul] at hNotDvd
      have h2 := (mul_le_of_le_one_left' (valuation_algebra_map_le_one6 Q P.lcInv)).trans_lt hlt
      rw [hNotDvd] at h2
      exact lt_irrefl _ h2
    have hRoot5 := valuation_root_eq_one_of_unit_const Q
      (f := fun j => aeval (b.chartX2 C A) (P.χ.coeff j) / ((1 : C.K) ^ s.σ.chartDegree2) ^ (s.σ.chartDegree2 - j))
      (by simp [hermitian_pairing_neg_left]) (fun j _ => by simpa using hreg _) (by simpa using h0) (h.scaled_char_poly_sum_eq_zero C one_ne_zero)
    rw [mul_one, map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 hNonneg))] at hRoot5
    exact good_reduction_of_scaled_derivative C ((hA.valuation_le_one_iff_nonvanishing Q).1 hx) hRoot5
  · have hx1 : 1 < Q.1 (b.chartX2 C A) := lt_of_not_ge hx
    have hx0 : b.chartX2 C A ≠ 0 := fun h0 => by simp [h0] at hx1
    have hs1 : AttainsDivisorBound (((4 : ℕ) : ℤ) • differentialDivisor k C.ξ) (b.chartTriple2 C A 0 * b.chartX2 C A) Q := by
      have e2 : b.chartTriple2 C A 0 * b.chartX2 C A = b.chartTriple2 C A 1 := by
        change _ * (b.chartTriple2 C A 1 / b.chartTriple2 C A 0) = _
        field_simp
      rw [e2]
      exact (hA.free Q).resolve_left fun h0 => hx ((hA.valuation_le_one_iff_nonvanishing Q).2 h0)
    have hCoeffBound : ∀ j ≤ s.σ.chartDegree2, Q.1 (aeval (b.chartX2 C A) (P.χ.coeff j) /
        (b.chartX2 C A ^ s.σ.chartDegree2) ^ (s.σ.chartDegree2 - j)) ≤ 1 := by
      intro j _
      rw [← pow_mul, Nat.mul_comm s.σ.chartDegree2]
      exact valuation_normalized_aeval_le_one Q hx1 (h.coeffDegreeBound j)
    have hl : P.lcInv * (P.χ.coeff 0).coeff (s.σ.chartDegree2 * s.σ.chartDegree2) = 1 := by
      have h2 := h.chartCoeff2.1
      rwa [RationalEquationData.normalizedConstantCoeff, coeff_C_mul] at h2
    have h0 : Q.1 (aeval (b.chartX2 C A) (P.χ.coeff 0) /
        (b.chartX2 C A ^ s.σ.chartDegree2) ^ (s.σ.chartDegree2 - 0)) = 1 := by
      rw [Nat.sub_zero, ← pow_mul]
      exact valuation_normalized_aeval_eq_one Q hx1 ((h.coeffDegreeBound 0).trans_eq (by rw [Nat.sub_zero]))
        (right_ne_zero_of_mul_eq_one hl)
    have hRoot5 := valuation_root_eq_one_of_unit_const Q
      (f := fun j => aeval (b.chartX2 C A) (P.χ.coeff j) / (b.chartX2 C A ^ s.σ.chartDegree2) ^ (s.σ.chartDegree2 - j))
      (by simp [hermitian_pairing_neg_left]) hCoeffBound h0 (h.scaled_char_poly_sum_eq_zero C hx0)
    rw [map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 (mul_ne_zero hNonneg hx0)))] at hRoot5
    exact good_reduction_of_scaled_derivative C hs1 hRoot5

end ArithmeticCore.FrobeniusProjectiveFiltration
