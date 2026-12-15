/- Reading edition
Derives finite and infinite place bounds for selected line class coefficients and
identifies the corresponding distinguished factors as explicit reciprocals.
-/

module
public import P.Arithmetic.T.TraceMatrixPatternsAndInverses

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω : Type} {V : ReducedBasisFamily hT s d Ω} {pivot : Fin (weightSpaceDimension s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (TraceMatrixPattern s)}

private theorem infinite_place_inv_nat_cast_le_one {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {q : ℕ}
    (hq : 0 < q) : v ((q : F)⁻¹) ≤ 1 := by
  have hWitness : v (q : F) = q := by
    rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  rw [map_inv₀, hWitness]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hq)

theorem LocalTraceScalingData.IsCompatibleLineClassChart.constraint_coeffs_finite {o : Ω} {h : LocalTraceScalingData V pivot A c δ o} {D : LineClassChart s Λ (V.X o).F}
    (hD : h.IsCompatibleLineClassChart D) {l : HeightOneSpectrum (𝓞 (V.X o).F)} (hl : h.initialData6 l ∈ Λ) :
    (∀ z ∈ D.selectiveStack (TraceMatrixPattern.toSelection Λ A pivot) ⟨_, hl⟩, FinitePlace.mk l z ≤ 1) ∧
      D.convolveMatrix (TraceMatrixPattern.toSelection Λ A pivot) ⟨_, hl⟩ = (h.U : (V.X o).F)⁻¹ := by
  have hfin := h.localCondition l
  have he : (h.initialData6 l).infiniteIndicator = 0 := by simp [TraceMatrixPattern.infiniteIndicator, hfin.finite]
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show FinitePlace.mk l (D.base.scale33 ^ (h.initialData6 l).infiniteIndicator) ≤ 1
        rw [he, pow_zero, map_one]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        exact (hD.table _ η).finite_place_le_one (fun c => hfin.mem η hη c) z hz
    · rw [hD.θ]
      show FinitePlace.mk l (if (h.initialData6 l).infinite then _ else 1) ≤ 1
      rw [hfin.finite]
      exact (map_one _).le
    · obtain ⟨N, hN, hIndexBound17⟩ := hfin.inverse
      rw [hD.M ⟨_, hl⟩ N hN j, mk_le_one_iff_valuation_le_one]
      show l.valuation _ (h.U * (h.q : (V.X o).F) ^ (8 * (h.initialData6 l).infiniteIndicator) * _ * N pivot j) ≤ 1
      rw [he, mul_zero, pow_zero, mul_one]
      exact hIndexBound17 j
  · show D.base.invU * D.base.scale33 ^ (h.initialData6 l).infiniteIndicator = _
    rw [he, pow_zero, mul_one, hD.invU]

theorem LocalTraceScalingData.uniform_infinite_place_line_bounds (s : WeightedBasisSetup) (c : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ {hT : ChartTreeHypotheses} {d : ℕ} {Ω : Type} {V : ReducedBasisFamily hT s d Ω} {pivot : Fin (weightSpaceDimension s.σ.g 4)} {A : ℕ}
      {δ : ℝ} {Λ : Set (TraceMatrixPattern s)} {o : Ω} {h : LocalTraceScalingData V pivot A c δ o} {D : LineClassChart s Λ (V.X o).F},
      h.IsCompatibleLineClassChart D → ∀ {v : InfinitePlace (V.X o).F} (hWitness : h.parameterData v ∈ Λ),
        (∀ z ∈ D.selectiveStack (TraceMatrixPattern.toSelection Λ A pivot) ⟨_, hWitness⟩, v z ≤ Real.exp (c' * (V.X o).size)) ∧
          D.convolveMatrix (TraceMatrixPattern.toSelection Λ A pivot) ⟨_, hWitness⟩ = ((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : (V.X o).F) := by
  obtain ⟨K, hK, hErrorBound18⟩ : ∃ K : ℝ, 2 ≤ K ∧ lagrangeCoeffConstant s.nodeErrorBound * 2 ^ (s.σ.chartDegree2 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.chartDegree2 * s.β.d + Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount) ≤ K :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
  refine ⟨max c 0 + K + 2, by linarith [le_max_right c 0], ?_⟩
  intro hT d Ω V pivot A δ Λ o h D hD v hWitness
  have hinf := h.finalEstimate v
  have he : (h.parameterData v).infiniteIndicator = 1 := by simp [TraceMatrixPattern.infiniteIndicator, hinf.infinite]
  have hAtomCount2 := (V.X o).one_le_size
  have hExpBound18 : K ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    have h1 : max c 0 + K + 2 ≤ (max c 0 + K + 2) * (V.X o).size :=
      le_mul_of_one_le_right (by linarith [le_max_right c 0]) hAtomCount2
    have h2 := Real.add_one_le_exp ((max c 0 + K + 2) * (V.X o).size)
    linarith [le_max_right c 0]
  have hExpLeExp : Real.exp (c * (V.X o).size) ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    gcongr
    linarith [le_max_left c 0, le_max_right c 0]
  have hf : ∀ i, V.f o i ∈ (V.X o).indexedComponent i.1.1 := fun i =>
    (V.reduced o i.1).span_eq ▸ Submodule.subset_span ⟨i.2, rfl⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show v (D.base.scale33 ^ (h.parameterData v).infiniteIndicator) ≤ _
        rw [he, pow_one, hD.scale33]
        linarith [infinite_place_inv_nat_cast_le_one v h.q_pos]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        have hz' := (hD.table ⟨_, hWitness⟩ η).infinite_place_constraint_coeff_bound (B := s.nodeErrorBound)
          (D := (8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank)
          (fun c => ((V.C o).extended_frame_values_bounded hf η c).smul _) ((V.C o).line_frame_degree_le η)
          s.nodeErrorBound_bounds.2.2 le_rfl hM (fun c => hinf.norm_le η hη c) z hz
        linarith
    · rw [hD.θ]
      show v (if (h.parameterData v).infinite then _ else 1) ≤ _
      simp only [hinf.infinite, ↓reduceIte]
      linarith [h.archimedean_assembly_bound v a]
    · obtain ⟨N, hN, hIndexBound17⟩ := hinf.inverse
      rw [hD.M ⟨_, hWitness⟩ N hN j]
      show v (h.U * (h.q : (V.X o).F) ^ (8 * (h.parameterData v).infiniteIndicator) * _ * N pivot j) ≤ _
      rw [he, mul_one]
      exact (hIndexBound17 j).trans hExpLeExp
  · show D.base.invU * D.base.scale33 ^ (h.parameterData v).infiniteIndicator = _
    rw [he, pow_one, hD.invU, hD.scale33]
    push_cast
    rw [mul_inv]

end ArithmeticCore.FrobeniusProjectiveFiltration
