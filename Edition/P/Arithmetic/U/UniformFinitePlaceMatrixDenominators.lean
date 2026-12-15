/- Reading edition
Combines matrix bounds inside and outside the exceptional set to obtain a common positive
denominator with an explicit logarithmic bound.
-/

module
public import P.Arithmetic.T.TraceMatrixPatternsAndInverses
public import P.Arithmetic.C.ChartReductionAndLocalLatticeEquality
public import P.Arithmetic.L.LocalFrameMatrixInversion

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e) {f : WeightedBasisIndex s.σ.g → X.K}

theorem exists_matrix_bounds_at_bad_place (hT : ChartTreeHypotheses) {Q : ℝ} {lam : WeightedBasisIndex s.σ.g → ℝ}
    (hf : ∀ k : PluricanonicalIndex s.σ.g, IsReducedBasis (X.indexedComponent k.1) ((C.selectedLineFrames hT).levelLattice (X.indexedComponent k.1) k.1)
      ((C.selectedLineFrames hT).norm s.nodeErrorBound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.selectedLineFrames hT).levelLattice (X.indexedComponent 4) 4, ∃ c : Fin (weightSpaceDimension s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∈ X.S) {r : X.F} (hr0 : r ≠ 0) (hr : l.valuation X.F r < 1) :
    ∃ t : TraceMatrixPattern s, ∀ (A : ℕ) (tendsto_inv_one : WeightedBasisIndex s.σ.g → X.F) (scale33 : X.F) pivot,
      C.FinitePlaceMatrixBounds f t (t.scale_transfer_props A tendsto_inv_one scale33) ((s.σ.chartDegree2 * s.β.d).factorial * (N₀ : X.F) ^ (s.σ.chartDegree2 * s.β.d) *
        r ^ (s.σ.chartDegree2 * s.β.d - 1)) pivot l := by
  classical
  have hfMem4 : ∀ i, f i ∈ X.indexedComponent i.1.1 := fun i => FrameSystem.mem_of_mem_unit_sublattice ((hf i.1).mem i.2)
  have hat : (C.selectedLineFrames hT).initialData6 l = selectedBranchLines (C.finitePlaceQuadruples l) := by
    simp [ChartFrameData.selectedLineFrames, hl]
  have hb := hf (PluricanonicalIndex.four2 s.σ.g s.σ.two_le)
  obtain ⟨c, γ, i, M, hc, hM, hWitness⟩ := FrameSystem.exists_eisenstein_monomial_inverse (C.pluricanonical_frame_bounds hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hr0 hr
  obtain ⟨t, hinf, hGood, hLine3, hSAux, hidx, hAuxStep⟩ := TraceMatrixPattern.exists_pattern_of_exponents (s := s) false false
    (L := selectedBranchLines (C.finitePlaceQuadruples l)) (c := c) (fun e => hat ▸ (hc e).1) (γ := γ) (fun e => (hc e).2.1)
    (i := i) fun e => (hc e).2.2.trans s.nodeErrorBound_bounds.1
  refine ⟨t, fun A tendsto_inv_one scale33 pivot => ?_⟩
  have hScaled8 : ∀ a, t.scale_transfer_props A tendsto_inv_one scale33 (s.pivotBasisIndex a) = 1 := fun a => by simp [TraceMatrixPattern.scale_transfer_props, hinf]
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [hLine3] at hη
    rcases c' with i' | _ | _
    · simp only [TraceMatrixPattern.scale_transfer_props, hinf, Bool.false_eq_true, ↓reduceIte, one_smul]
      exact (FrameSystem.mem_unit_sublattice_iff.1 ((hf i'.1).mem i'.2) l).2 η (hat ▸ hη)
    · simp only [TraceMatrixPattern.scale_transfer_props, hGood, Bool.false_eq_true, ↓reduceIte, zero_smul]
      exact zero_mem _
    · simp only [TraceMatrixPattern.scale_transfer_props, one_smul]
      exact C.line_multiplier_mem_at_finite_place hη
  obtain ⟨N, hN1, hNM⟩ := C.exists_inverse_traceCoefficientMatrix hfMem4 t (sc := t.scale_transfer_props A tendsto_inv_one scale33) (fun a => by rw [hScaled8]; exact one_ne_zero) (M := M) (by
    have hMapEq2 : (Matrix.of fun e a => ((C.eventual_base_mem (t.line e)).tracePoly
        ((C.eventual_base_mem (t.line e)).triv 4 (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.scale_transfer_props A tendsto_inv_one scale33 c • C.extendedFrameValues f (t.line e) c) ^ (t.to_exp_poly e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => ((C.selectedLineFrames hT).frame (c e)).trivializedProductTraceCoeff 4 (fun a => f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩)
          (γ e) (i e) (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [hAuxStep X.K (fun c => t.scale_transfer_props A tendsto_inv_one scale33 c • C.extendedFrameValues f (t.line e) c) e]
      simp only [hScaled8, one_smul, hidx, hSAux, Frame.trivializedProductTraceCoeff]
      rfl
    rw [hMapEq2]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [hScaled8, one_mul] at h
  rw [hScaled8, mul_one, h]
  exact hWitness pivot j

private theorem valuation_nat_cast_le_one (l : HeightOneSpectrum (𝓞 X.F)) (n : ℕ) : l.valuation X.F (n : X.F) ≤ 1 := by
  simpa using l.valuation_le_one (n : 𝓞 X.F)

private theorem FinitePlaceMatrixBounds.mul_scale_of_valuation_le_one {t : TraceMatrixPattern s} {sc : ExtendedBasisIndex s.σ.g → X.F} {z w : X.F}
    {pivot : Fin (weightSpaceDimension s.σ.g 4)} {l : HeightOneSpectrum (𝓞 X.F)} (h : C.FinitePlaceMatrixBounds f t sc z pivot l)
    (hw : l.valuation X.F w ≤ 1) : C.FinitePlaceMatrixBounds f t sc (w * z) pivot l := by
  obtain ⟨N, hN, hWitness⟩ := h.inverse
  exact ⟨h.finite, h.mem, N, hN, fun j => by
    rw [mul_assoc w z, mul_assoc w, map_mul]
    exact mul_le_one' hw (hWitness j)⟩

private theorem exists_matrix_bounds_at_good_place {J : ℝ} (he : X.IsIntegralSpanningBasis J e) (hT : ChartTreeHypotheses) {Q : ℝ}
    {lam : WeightedBasisIndex s.σ.g → ℝ}
    (hf : ∀ k : PluricanonicalIndex s.σ.g, IsReducedBasis (X.indexedComponent k.1) ((C.selectedLineFrames hT).levelLattice (X.indexedComponent k.1) k.1)
      ((C.selectedLineFrames hT).norm s.nodeErrorBound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.selectedLineFrames hT).levelLattice (X.indexedComponent 4) 4, ∃ c : Fin (weightSpaceDimension s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ t : TraceMatrixPattern s, ∀ (A : ℕ) (tendsto_inv_one : WeightedBasisIndex s.σ.g → X.F) (scale33 : X.F) pivot,
      C.FinitePlaceMatrixBounds f t (t.scale_transfer_props A tendsto_inv_one scale33) (N₀ : X.F) pivot l := by
  classical
  set c₀ : s.LineIndex := .inl (C.pair l).1 with hc₀
  have hat : (C.selectedLineFrames hT).initialData6 l = {c₀} := by simp [ChartFrameData.selectedLineFrames, hl, c₀]
  have hW := C.selected_frame_good_reduction he hl
  have hb := hf (PluricanonicalIndex.four2 s.σ.g s.σ.two_le)
  obtain ⟨j, i, M, hji, hM, hWitness⟩ := FrameSystem.exists_trace_coeff_inverse (C.pluricanonical_frame_bounds hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hat hW (C.weierstrass_y_bounded c₀)
  obtain ⟨t, hinf, hGood, hLine3, hSAux, hidx, hAuxStep⟩ := TraceMatrixPattern.exists_lp_coordinate_of_cells (s := s) false true
    (L := {c₀}) (c := fun _ => c₀) (fun _ => rfl) (γ := j) (fun e => (hji e).1.trans_le (C.line_frame_degree_le c₀))
    (i := i) fun e => (hji e).2.trans s.nodeErrorBound_bounds.2.1
  refine ⟨t, fun A tendsto_inv_one scale33 pivot => ?_⟩
  have hScaled8 : ∀ c, t.scale_transfer_props A tendsto_inv_one scale33 c = 1 := by
    rintro (c | _ | _) <;> simp [TraceMatrixPattern.scale_transfer_props, hinf, hGood]
  have hfMem4 : ∀ i, f i ∈ X.indexedComponent i.1.1 := fun i => FrameSystem.mem_of_mem_unit_sublattice ((hf i.1).mem i.2)
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [hLine3, Set.mem_singleton_iff] at hη
    subst hη
    rw [hScaled8, one_smul]
    rcases c' with i' | _ | _
    · exact (FrameSystem.mem_unit_sublattice_iff.1 ((hf i'.1).mem i'.2) l).2 _ (by rw [hat]; rfl)
    · exact hW.y_mem_parameterClosure
    · exact C.selected_auxiliary_mem_frame_lattice he hl (l := l)
  obtain ⟨N, hN1, hNM⟩ := C.exists_inverse_traceCoefficientMatrix hfMem4 t (sc := t.scale_transfer_props A tendsto_inv_one scale33)
    (fun a => by rw [hScaled8]; exact one_ne_zero) (M := M) (by
    have hMapEq2 : (Matrix.of fun e a => ((C.eventual_base_mem (t.line e)).tracePoly
        ((C.eventual_base_mem (t.line e)).triv 4 (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.scale_transfer_props A tendsto_inv_one scale33 c • C.extendedFrameValues f (t.line e) c) ^ (t.to_exp_poly e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => (((C.selectedLineFrames hT).frame c₀).tracePoly (((C.selectedLineFrames hT).frame c₀).triv 4
          (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) * C.chartY3 (C.pair l).1 ^ j e)).coeff (i e) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [hAuxStep X.K (fun c => t.scale_transfer_props A tendsto_inv_one scale33 c • C.extendedFrameValues f (t.line e) c) e]
      simp only [hScaled8, one_smul, hidx, hSAux]
      rfl
    rw [hMapEq2]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [hScaled8, one_mul] at h
  rw [hScaled8, mul_one, h]
  exact hWitness pivot j

theorem exists_matrix_bounds_nat_mul_index {J : ℝ} (he : X.IsIntegralSpanningBasis J e) (hT : ChartTreeHypotheses) {Q : ℝ} {lam : WeightedBasisIndex s.σ.g → ℝ}
    (hf : ∀ k : PluricanonicalIndex s.σ.g, IsReducedBasis (X.indexedComponent k.1) ((C.selectedLineFrames hT).levelLattice (X.indexedComponent k.1) k.1)
      ((C.selectedLineFrames hT).norm s.nodeErrorBound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ}
    (hN : ∀ u ∈ (C.selectedLineFrames hT).levelLattice (X.indexedComponent 4) 4, ∃ c : Fin (weightSpaceDimension s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) (n : ℕ) :
    ∃ t : TraceMatrixPattern s, ∀ (A : ℕ) (tendsto_inv_one : WeightedBasisIndex s.σ.g → X.F) (scale33 : X.F) pivot,
      C.FinitePlaceMatrixBounds f t (t.scale_transfer_props A tendsto_inv_one scale33) ((n * N₀ : ℕ) : X.F) pivot l := by
  by_cases hN₀ : N₀ = 0
  · obtain ⟨N', hNPrimeNeZero2, -, hN'⟩ := (hf (PluricanonicalIndex.four2 s.σ.g s.σ.two_le)).index
    obtain ⟨t, ht⟩ := C.exists_matrix_bounds_at_good_place he hT hf hNPrimeNeZero2.ne' hN' hl
    refine ⟨t, fun A tendsto_inv_one scale33 pivot => ?_⟩
    convert (ht A tendsto_inv_one scale33 pivot).mul_scale_of_valuation_le_one C (w := 0) (by simp) using 1
    simp [hN₀]
  · obtain ⟨t, ht⟩ := C.exists_matrix_bounds_at_good_place he hT hf hN₀ hN hl
    refine ⟨t, fun A tendsto_inv_one scale33 pivot => ?_⟩
    convert (ht A tendsto_inv_one scale33 pivot).mul_scale_of_valuation_le_one C (valuation_nat_cast_le_one l n) using 1
    push_cast
    rfl

private theorem one_le_chart_degree_mul_d (s : WeightedBasisSetup) : 1 ≤ s.σ.chartDegree2 * s.β.d := by
  have h := s.σ.two_le
  have : 0 < s.σ.chartDegree2 := by unfold RectangleRepresentation.chartDegree2; omega
  exact Nat.mul_pos this s.β.d_pos

private theorem log_prod_abs_norm_le_size (X : Datum3 s.σ.g d) :
    Real.log (∏ l ∈ X.S, Ideal.absNorm l.asIdeal : ℕ) ≤ d * X.size := by
  have hNonzero : ∀ l ∈ X.S, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot
  have hDiscr : 0 ≤ Real.log |(discr X.F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr X.F| := Int.one_le_abs (discr_ne_zero X.F)
    exact_mod_cast h
  have hd : (0 : ℝ) < d := by
    rw [← X.finrank_eq]
    exact_mod_cast Module.finrank_pos
  rw [Nat.cast_prod, Real.log_prod hNonzero]
  simp only [Datum3.size, conductorSize2, X.finrank_eq]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hd.ne']
  nlinarith

theorem exists_uniform_matrix_denominator {J : ℝ} (he : X.IsIntegralSpanningBasis J e) (hT : ChartTreeHypotheses) {Q : ℝ} {lam : WeightedBasisIndex s.σ.g → ℝ}
    (hf : ∀ k : PluricanonicalIndex s.σ.g, IsReducedBasis (X.indexedComponent k.1) ((C.selectedLineFrames hT).levelLattice (X.indexedComponent k.1) k.1)
      ((C.selectedLineFrames hT).norm s.nodeErrorBound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩) :
    ∃ U : ℕ, 0 < U ∧ Real.log U ≤ Real.log (s.σ.chartDegree2 * s.β.d).factorial +
        (s.σ.chartDegree2 * s.β.d : ℕ) * (Real.log Q + d * X.size) ∧
      ∀ l, ∃ t : TraceMatrixPattern s, ∀ (A : ℕ) (tendsto_inv_one : WeightedBasisIndex s.σ.g → X.F) (scale33 : X.F) pivot,
        C.FinitePlaceMatrixBounds f t (t.scale_transfer_props A tendsto_inv_one scale33) U pivot l := by
  classical
  have hb := hf (PluricanonicalIndex.four2 s.σ.g s.σ.two_le)
  obtain ⟨N₀, hN₀, hIndexBound13, hN⟩ := hb.index
  obtain ⟨m, hm⟩ : ∃ m, s.σ.chartDegree2 * s.β.d = m + 1 := ⟨_, (Nat.sub_add_cancel (one_le_chart_degree_mul_d s)).symm⟩
  set r : ℕ := ∏ l ∈ X.S, Ideal.absNorm l.asIdeal with hr
  have hr0 : 0 < r := Finset.prod_pos fun l _ => Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  refine ⟨(s.σ.chartDegree2 * s.β.d).factorial * N₀ ^ (s.σ.chartDegree2 * s.β.d) * r ^ (s.σ.chartDegree2 * s.β.d - 1),
    by positivity, ?_, fun l => ?_⟩
  · have hLogNormBound : Real.log N₀ ≤ Real.log Q := Real.log_le_log (by exact_mod_cast hN₀) hIndexBound13
    have hLogRNonneg : 0 ≤ Real.log r := Real.log_natCast_nonneg r
    have hLogAux3 : Real.log r ≤ d * X.size := log_prod_abs_norm_le_size X
    rw [hm, Nat.add_sub_cancel]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  by_cases hl : l ∈ X.S
  · have hrAux : (r : 𝓞 X.F) ∈ l.asIdeal := by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun l => Ideal.absNorm l.asIdeal) hl
      rw [hr, hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have hrv : l.valuation X.F (r : X.F) < 1 := by
      simpa using (l.valuation_lt_one_iff_mem (r : 𝓞 X.F)).2 hrAux
    obtain ⟨t, ht⟩ := C.exists_matrix_bounds_at_bad_place hT hf hN₀.ne' hN hl (Nat.cast_ne_zero.2 hr0.ne') hrv
    refine ⟨t, fun A tendsto_inv_one scale33 pivot => ?_⟩
    convert ht A tendsto_inv_one scale33 pivot using 1
    push_cast
    rfl
  · obtain ⟨t, ht⟩ := C.exists_matrix_bounds_nat_mul_index he hT hf hN hl
      ((s.σ.chartDegree2 * s.β.d).factorial * N₀ ^ m * r ^ m)
    refine ⟨t, fun A tendsto_inv_one scale33 pivot => ?_⟩
    convert ht A tendsto_inv_one scale33 pivot using 2
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
