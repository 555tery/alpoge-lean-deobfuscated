/- Reading edition
Bounds every selected stack element at an infinite place by an exponential in the datum
size under compatible local trace scaling assumptions.
-/

module
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.L.LocalTraceScalingPlaceBounds
public import P.Arithmetic.B.BranchDifferenceScalingConditions
public import P.Arithmetic.W.WeightedSetupConstantBounds
import all P.Arithmetic.L.LocalTraceScalingPlaceBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type} {V : ReducedBasisFamily hT s d Ω}
  {pivot : Fin (weightSpaceDimension s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (TraceMatrixPattern s)} {o : Ω}
  {h : LocalTraceScalingData V pivot A c δ o} {D : LineClassChart s Λ (V.X o).F}

theorem LocalTraceScalingData.IsCompatibleLineClassChart.selective_stack_infinite_place_le (hG : Good G) (hs : s.PolynomialSizeBound b) (hc : c ≤ b) (hD : h.IsCompatibleLineClassChart D)
    {v : InfinitePlace (V.X o).F} (hWitness : h.parameterData v ∈ Λ) :
    ∀ z ∈ D.selectiveStack (TraceMatrixPattern.toSelection Λ A pivot) ⟨_, hWitness⟩, v z ≤ Real.exp ((jump2^[5] G b : ℕ) * (V.X o).size) := by
  set K := max s.frameScalingBound 2
  have hK : 2 ≤ K := le_max_right _ _
  have hErrorBound18 : lagrangeCoeffConstant s.nodeErrorBound * 2 ^ (s.σ.chartDegree2 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.chartDegree2 * s.β.d + Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount) ≤ K :=
    (le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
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
  have key : ∀ z ∈ D.selectiveStack (TraceMatrixPattern.toSelection Λ A pivot) ⟨_, hWitness⟩, v z ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    intro z hz
    rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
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
  have hb : (max c 0 + K + 2 : ℝ) ≤ (G^[42] b : ℕ) := by
    have h0 : max c 0 ≤ (G^[40] b : ℕ) := hG.le_cast_iterate_of_le (i := 0) (max_le hc (Nat.cast_nonneg _)) (by omega)
    have h1 : K ≤ (G^[40] b : ℕ) := max_le (hs.frame_scaling_bound_le (i := 0) hG) (hG.cast_le_iterate (hG.le_iterate_add_two_of_le_thousand2 (i := 38) (by norm_num)))
    have h2 : (2 : ℝ) ≤ (G^[41] b : ℕ) := hG.cast_le_iterate (hG.le_iterate_add_two_of_le_thousand2 (i := 39) (by norm_num))
    exact hG.real_add_le_next_iterate (hG.real_add_le_next_iterate h0 h1) h2
  have hj : (G^[42] b : ℝ) ≤ (jump2^[5] G b : ℕ) :=
    Nat.cast_le.2 (hG.le_jump_iterate_of_le_count (k := 1) (hG.le_jump_of_billion_iterates (n := 42) (by norm_num) le_rfl) (by norm_num))
  exact fun z hz => (key z hz).trans (Real.exp_le_exp.2 (by nlinarith))

end ArithmeticCore.FrobeniusProjectiveFiltration
