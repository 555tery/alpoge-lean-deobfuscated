/- Reading edition
Bounds a sum involving projective forms by logarithms of a Gram determinant and squared
norm, and transfers a boundary form bound to circle averages.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.GramAndBoundaryEstimates

open ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

theorem sub_sum_projective_form_le_log_gram (hGram5 : GramExistenceAndDeterminantChange) {y : ComplexVec N} (hy : y ≠ 0) {V : Fin n → ComplexVec N}
    (hV : 0 < blockMinGram (Fin.cons y V : Fin (n + 1) → ComplexVec N)) :
    (n : ℝ) - ∑ j, projectiveMetricSq y (V j) ≤
      -Real.log (blockMinGram (Fin.cons y V : Fin (n + 1) → ComplexVec N)) + (n + 1) * Real.log (normSq2 y) := by
  set S := ∑ j, projectiveMetricSq y (V j) with hS4
  set g := blockMinGram (Fin.cons y V : Fin (n + 1) → ComplexVec N) with hg
  have hG := (hGram5 N n).2 y hy
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ((hG.2 (V j)).2.1)
  have hle : g ≤ normSq2 y ^ (n + 1) * (S / n) ^ n := hG.1 V
  have hPos : 0 < normSq2 y ^ (n + 1) * (S / n) ^ n := lt_of_lt_of_le hV hle
  have ha : normSq2 y ^ (n + 1) ≠ 0 := fun h => by rw [h, zero_mul] at hPos; exact lt_irrefl _ hPos
  have hb : (S / n) ^ n ≠ 0 := fun h => by rw [h, mul_zero] at hPos; exact lt_irrefl _ hPos
  have hLogLe : Real.log g ≤ (n + 1) * Real.log (normSq2 y) + n * Real.log (S / n) := by
    have := Real.log_le_log hV hle
    rw [Real.log_mul ha hb, Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hLogPow : (n : ℝ) * Real.log (S / n) ≤ S - n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [hS4]
    · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
      have hSn : S / n ≠ 0 := fun h => hb (by rw [h]; exact zero_pow hpos.ne')
      have hSDivPos : 0 < S / n := lt_of_le_of_ne (div_nonneg hS0 hn.le) (Ne.symm hSn)
      have := Real.log_le_sub_one_of_pos hSDivPos
      calc (n : ℝ) * Real.log (S / n) ≤ n * (S / n - 1) := mul_le_mul_of_nonneg_left this hn.le
        _ = S - n := by field_simp
  linarith

private lemma hermitian_form_smul4 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : ComplexVec k) :
    realQuadraticForm H (c • V) = ‖c‖ ^ 2 * realQuadraticForm H V := by
  unfold realQuadraticForm
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma continuous_hermitian_form3 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × ComplexVec k => realQuadraticForm (Matrix.of p.1) p.2 := by
  unfold realQuadraticForm
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

theorem sum_circleAverage_tripleForm_le (hWeightNorm : FormRepresentationInput) (C : MetricCone3 N n) {δ : ℝ} {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {X : ℂ → ComplexVec N} {b : ℂ → Fin n → ComplexVec N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.tripleForm δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.tripleForm δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, hHBound, hH⟩ := (hWeightNorm N n C δ φ hφ).1
  have hSphereSub : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.tripleForm δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have hXCont : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have hHXCont : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := hHBound.comp hXCont fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (continuous_hermitian_form3 (k := N)).comp_continuousOn (hHXCont.prodMk hV)
    refine (hQ.mono hSphereSub).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (hSphereSub hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.tripleForm δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have hzNorm : ‖z‖ = 1 := by simpa using hz
    have hXz := hXC z (hSphereSub hz)
    calc ∑ j, C.tripleForm δ φ (X z) (z • b z j) = ∑ j, C.tripleForm δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) hXz).2, (hH (X z) hXz).2, hermitian_form_smul4, hzNorm, one_pow, one_mul]
      _ ≤ n := hs z hz

end ArithmeticCore.Hyperbolic2.GramAndBoundaryEstimates
