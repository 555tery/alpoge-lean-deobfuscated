/- Reading edition
Expresses the chart tuple through a block triangular matrix of determinant wʳ, deduces a
log volume difference of r times the log scale, and assembles span and two sided gauge
bounds.
-/

import P.Arithmetic.G.GaugeOnPairChartTuple

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}

def upperBlockMatrix2 (r : ℕ) (w : Ω) : Matrix (Fin (r + r)) (Fin (r + r)) Ω :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 1 0 (w • 1))

theorem det_upper_block_matrix (w : Ω) : (upperBlockMatrix2 r w).det = w ^ r := by
  simp [upperBlockMatrix2, Matrix.det_fromBlocks_zero₂₁]

theorem pairChartTuple_eq_matrix_mul (f : Fin r → V) (f' : Fin r → V') (w : Ω) (k : Fin (r + r)) :
    graphAndScaledLeft f f' w k = ∑ l, upperBlockMatrix2 r w k l • splitPairTuple f f' l := by
  rw [sum_smul_splitPairTuple]
  induction k using Fin.addCases with
  | left i =>
    simp only [graphAndScaledLeft, upperBlockMatrix2, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_left,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    simp [Matrix.one_apply]
  | right i =>
    simp only [graphAndScaledLeft, upperBlockMatrix2, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    simp [Matrix.one_apply]

theorem log_volume_diff_pairChartTuple (hN : LocalNormProperties Ω (V × V') (V × V') b) {μ : V × V' → ℝ≥0}
    (hDiffBound9 : IsOrthonormal2 b μ (graphAndScaledLeft f f' w)) (hf : IsOrthonormal2 b ν f) (hf' : IsOrthonormal2 b ν' f') (hw0 : w ≠ 0) (n : ℕ)
    (u : Fin n → V × V') (hu : LinearIndependent Ω u)
    (hmem : ∀ i, u i ∈ Submodule.span Ω (Set.range (graphAndScaledLeft f f' w))) (hn : n = r + r) :
    size2 (determinantNorm Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u) - size2 (determinantNorm Ω μ u) = r * size2 (b w) := by
  subst hn
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (hmem i)
  have hu' : u = fun i => ∑ k, M i k • graphAndScaledLeft f f' w k := funext fun i => (hM i).symm
  have h1 : determinantNorm Ω μ u = b (Matrix.of M).det := by
    rw [hu', ← hN.change2 μ (r + r) _ (Matrix.of M) hDiffBound9]
    rfl
  have h2 : determinantNorm Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u = b (Matrix.of M * upperBlockMatrix2 r w).det := by
    rw [← hN.change2 _ (r + r) _ _ (isOrthonormal_splitPairTuple hf hf')]
    congr 1
    rw [hu']
    funext i
    simp only [pairChartTuple_eq_matrix_mul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul, Matrix.of_apply]
    exact Finset.sum_comm
  have hDetAux4 : (Matrix.of M).det ≠ 0 := by
    intro h
    obtain ⟨v, hNz2, hWitness⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply hNz2
    funext i
    refine Fintype.linearIndependent_iff.mp hu v ?_ i
    rw [hu']
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun hWitness k
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [this, zero_smul]
  rw [h1, h2, Matrix.det_mul, det_upper_block_matrix, map_mul, map_pow,
    neg_log_mul ((b.ne_zero_iff).mpr hDetAux4) (pow_ne_zero _ ((b.ne_zero_iff).mpr hw0)), neg_log_pow]
  ring

theorem span_and_norm_bounds_of_pairChart (hG : SpanGaugeMappingBounds) (hN : LocalNormProperties Ω (V × V') (V × V') b) (hf : IsOrthonormal2 b ν f)
    (hf' : IsOrthonormal2 b ν' f') (hw0 : w ≠ 0) (hw : b w ≤ 1) {A : Set (V × V')}
    (hA₁ : ∀ k, graphAndScaledLeft f f' w k ∈ A)
    (hA₂ : A ⊆ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')))
    (hDecomp46 : ∀ p ∈ A, ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧
      ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ b w) :
    Submodule.span Ω A = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      HasOrthogonalBasis b (spanGauge b A) ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν p.1 ⊔ ν' p.2) (spanGauge b A)
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * size2 (b w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν p.1 ⊔ ν' p.2 ≤ spanGauge b A p ∧ b w * spanGauge b A p ≤ ν p.1 ⊔ ν' p.2 := by
  have hDiffBound9 := isOrthonormal_gauge_pairChartTuple hG hf hf' hw0 hA₁ hDecomp46
  have hSpan := span_pairChartTuple f f' hw0
  rw [← hSpan]
  refine ⟨le_antisymm ((Submodule.span_le.mpr hA₂).trans hSpan.ge)
    (Submodule.span_mono (Set.range_subset_iff.mpr hA₁)), ⟨r + r, _, rfl, hDiffBound9⟩, ?_, ?_⟩
  · have : FiniteDimensional Ω (Submodule.span Ω (Set.range (graphAndScaledLeft f f' w))) :=
      FiniteDimensional.span_of_finite Ω (Set.finite_range _)
    unfold drop
    exact log_volume_diff_pairChartTuple hN hDiffBound9 hf hf' hw0 _ _ (linearIndependent_and_span_base _).1 (basis_vector_mem _) (HasOrthogonalBasis.finrank_eq_of_span_eq hDiffBound9 rfl)
  · intro p hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
    exact gauge_comparison_pairChartTuple hDiffBound9 hf hf' hw c

end ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction
