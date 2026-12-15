/- Reading edition
Relates nonvanishing of the minor vector to frame independence, expresses the logarithmic
Gram determinant’s Levi form projectively and proves invariance under local frame changes.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.FrameMinorInvariance

variable {N k : ℕ}

def minorVector (B : Fin k → ComplexVec N) : ComplexVec (Fintype.card (Fin k → Fin N)) :=
  fun m => columnMinor B ((Fintype.equivFin (Fin k → Fin N)).symm m)

private lemma sq_norm_reindexed_minors (B : Fin k → ComplexVec N) : normSq2 (minorVector B) = normSq2 (columnMinor B) := by
  unfold normSq2 minorVector
  exact Equiv.sum_comp (Fintype.equivFin (Fin k → Fin N)).symm (fun α => ‖columnMinor B α‖ ^ 2)

private lemma sq_norm_eq_zero_iff {ι : Type} [Fintype ι] (v : ι → ℂ) : normSq2 v = 0 ↔ v = 0 := by
  unfold normSq2
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h
    funext i
    simpa using h i (Finset.mem_univ i)
  · rintro rfl i _
    simp

theorem minors_ne_zero_iff_independent (hG : GramExistenceAndDeterminantChange) (B : Fin k → ComplexVec N) : minorVector B ≠ 0 ↔ LinearIndependent ℂ B := by
  obtain ⟨h1, h2, -⟩ := (hG N k).1 B
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hg : 0 ≤ blockMinGram B := by
    have : 0 ≤ normSq2 (columnMinor B) := Finset.sum_nonneg fun _ _ => by positivity
    rw [← h1] at this
    exact (mul_nonneg_iff_of_pos_left hk).mp this
  rw [← h2, Ne, ← sq_norm_eq_zero_iff, sq_norm_reindexed_minors, ← h1, mul_eq_zero]
  constructor
  · intro h
    rcases lt_or_eq_of_le hg with hlt | heq
    · exact hlt
    · exact absurd (Or.inr heq.symm) h
  · rintro h (h0 | h0)
    · exact hk.ne' h0
    · exact h.ne' h0

private lemma analytic_at_minor {B : ℂ → Fin k → ComplexVec N} {z : ℂ} (hB : AnalyticAt ℂ B z) (α : Fin k → Fin N) :
    AnalyticAt ℂ (fun t => columnMinor (B t) α) z := by
  have he : ∀ a i, AnalyticAt ℂ (fun t => B t a i) z := fun a i =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hB a) i
  unfold columnMinor
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine (Finset.univ.analyticAt_fun_sum fun σ _ => ?_)
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ => he _ _)

theorem analyticAt_frame_minors {B : ℂ → Fin k → ComplexVec N} {z : ℂ} (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun t => minorVector (B t)) z :=
  analyticAt_pi_iff.mpr fun _ => analytic_at_minor hB _

theorem levi_log_gram_eq_projective_minors (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) {B : ℂ → Fin k → ComplexVec N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hli : LinearIndependent ℂ (B z)) :
    leviForm2 (fun t => Real.log (blockMinGram (B t))) z 1 = projectiveMetricSq (minorVector (B z)) (deriv (fun t => minorVector (B t)) z) := by
  set g := fun t => minorVector (B t) with hgDef2
  have hga : AnalyticAt ℂ g z := analyticAt_frame_minors hB
  have hEvalNe35 : g z ≠ 0 := (minors_ne_zero_iff_independent hG _).mpr hli
  have hEventually43 : ∀ᶠ t in 𝓝 z, g t ≠ 0 := hga.continuousAt.eventually_ne hEvalNe35
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have heq : (fun t => Real.log (blockMinGram (B t))) =ᶠ[𝓝 z]
      fun t => Real.log (normSq2 (g t)) - Real.log k.factorial := by
    filter_upwards [hEventually43] with t ht
    have h1 := ((hG N k).1 (B t)).1
    have hn : normSq2 (g t) ≠ 0 := fun h => ht ((sq_norm_eq_zero_iff _).mp h)
    rw [← Real.log_div hn hk, hgDef2]
    dsimp only
    rw [sq_norm_reindexed_minors, ← h1]
    field_simp
  have hsub : fderiv ℝ (fun t => Real.log (normSq2 (g t)) - Real.log k.factorial) =
      fderiv ℝ (fun t => Real.log (normSq2 (g t))) := funext fun x => fderiv_sub_const _
  have hLevi : leviForm2 (fun t => Real.log (blockMinGram (B t))) z 1 = leviForm2 (fun t => Real.log (normSq2 (g t))) z 1 := by
    unfold leviForm2
    rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq, hsub]
  have hSqAux : ContDiff ℝ 2 (fun w : ComplexVec (Fintype.card (Fin k → Fin N)) => normSq2 w) := by
    unfold normSq2
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hnz : normSq2 (g z) ≠ 0 := fun h => hEvalNe35 ((sq_norm_eq_zero_iff _).mp h)
  have hcd : ContDiffAt ℝ 2 (fun w : ComplexVec (Fintype.card (Fin k → Fin N)) => Real.log (normSq2 w)) (g z) :=
    (Real.contDiffAt_log.mpr hnz).comp (g z) hSqAux.contDiffAt
  rw [hLevi]
  have hchain := hL.2.1 ℂ (ComplexVec (Fintype.card (Fin k → Fin N))) (fun w => Real.log (normSq2 w)) g z 1 hcd hga
  exact hchain.trans ((((hG _ 0).2 (g z) hEvalNe35).2 (deriv g z)).1)

private lemma exists_det_factor_of_span {B B' : Fin k → ComplexVec N} (h : ∀ a, B' a ∈ Submodule.span ℂ (Set.range B)) :
    ∃ M : Matrix (Fin k) (Fin k) ℂ, ∀ β, columnMinor B' β = M.det * columnMinor B β := by
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h a)
  refine ⟨Matrix.of M, fun β => ?_⟩
  unfold columnMinor
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp [Matrix.mul_apply, ← hM a, Finset.sum_apply]

theorem projective_minors_eq_of_local_span (hG : GramExistenceAndDeterminantChange) {B B' : ℂ → Fin k → ComplexVec N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hB' : AnalyticAt ℂ B' z) (hli : LinearIndependent ℂ (B z)) (hLinIndep : LinearIndependent ℂ (B' z))
    (hSpan : ∀ᶠ t in 𝓝 z, ∀ a, B' t a ∈ Submodule.span ℂ (Set.range (B t))) :
    projectiveMetricSq (minorVector (B z)) (deriv (fun t => minorVector (B t)) z) =
      projectiveMetricSq (minorVector (B' z)) (deriv (fun t => minorVector (B' t)) z) := by
  set g := fun t => minorVector (B t) with hgDef2
  set g' := fun t => minorVector (B' t) with hAuxDef2
  have hga : AnalyticAt ℂ g z := analyticAt_frame_minors hB
  have hEvalNe35 : g z ≠ 0 := (minors_ne_zero_iff_independent hG _).mpr hli
  have hDerivNe5 : g' z ≠ 0 := (minors_ne_zero_iff_independent hG _).mpr hLinIndep
  obtain ⟨m, hm0⟩ := Function.ne_iff.mp hEvalNe35
  have hm : g z m ≠ 0 := by simpa using hm0
  have hExpFactor : AnalyticAt ℂ (fun t => g t m) z := analytic_at_minor hB _
  have hAnalytic5 : AnalyticAt ℂ (fun t => g' t m) z := analytic_at_minor hB' _
  set r := fun t => g' t m / g t m with hrDef
  have hra : AnalyticAt ℂ r z := hAnalytic5.div hExpFactor hm
  have hEventually43 : ∀ᶠ t in 𝓝 z, g t m ≠ 0 := hExpFactor.continuousAt.eventually_ne hm
  have hgEq5 : g' =ᶠ[𝓝 z] fun t => r t • g t := by
    filter_upwards [hEventually43, hSpan] with t ht hs
    obtain ⟨M, hM⟩ := exists_det_factor_of_span hs
    have hDetAux4 : M.det = r t := by
      have h0 := hM ((Fintype.equivFin _).symm m)
      rw [hrDef]
      dsimp only
      rw [eq_div_iff ht]
      exact h0.symm
    funext β
    simp only [Pi.smul_apply, smul_eq_mul, hgDef2, hAuxDef2, minorVector]
    rw [hM, hDetAux4]
  have hd : deriv g' z = r z • deriv g z + deriv r z • g z := by
    rw [hgEq5.deriv_eq]
    exact deriv_fun_smul hra.differentiableAt hga.differentiableAt
  have hz : g' z = r z • g z := hgEq5.eq_of_nhds
  have hZEstimate : r z ≠ 0 := by
    intro h0
    apply hDerivNe5
    rw [hz, h0, zero_smul]
  show projectiveMetricSq (g z) (deriv g z) = projectiveMetricSq (g' z) (deriv g' z)
  rw [hd, hz]
  exact ((((hG _ 0).2 (g z) hEvalNe35).2 (deriv g z)).2.2.2 (r z) (deriv r z) hZEstimate).symm

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.FrameMinorInvariance
