/- Reading edition
Combines many intermediate estimates on form heights, growth, saturated families and cone
behaviour to assemble a logarithmic cone step for a cone with given parameters.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.ProjectiveFormCircleAverages
import P.Hyperbolicity.A.AnalyticConeDiscBoundsAndVariations
import P.Hyperbolicity.L.LogGramAndBoundaryFormEstimates
import P.Hyperbolicity.G.GreenEnergyComparisonOnDisc

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

open ProjectiveFormAverages AnalyticConeDiscBoundsAndVariations GramAndBoundaryEstimates GreenEnergyComparison

theorem assemble_log_cone_step : NearMaximizerWeightLowerBoundStep := by
  intro _ hSecondary hInitial4 _ formHeight2 hGSize hGrowth9 product_le_saturatedFamily hPhiEstimate hConeEstimate hChooseBound N n C δ φ hδ hsup
  have hφ : isScaleInvariantSmooth φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := hGrowth9 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨compatLocus, hTPow2⟩ := hGSize N n C.toCone T
  obtain ⟨BoxTagIndex, hDegreeEstimate⟩ := hA₀ compatLocus
  obtain ⟨ρ, hρ, tFiltered, hT₄⟩ := product_le_saturatedFamily N n C.toCone (max compatLocus (3 * |BoxTagIndex| + 2 * BoxTagIndex ^ 2 * (volume (ball (0 : ℂ) 1)).toReal))
  obtain ⟨hOneMul, hRatioMem4⟩ := hChooseBound N (max (max compatLocus (3 * |BoxTagIndex| + 2 * BoxTagIndex ^ 2 * (volume (ball (0 : ℂ) 1)).toReal)) (N * compatLocus))
  set step2 := 3 * |BoxTagIndex| + 2 * BoxTagIndex ^ 2 * (volume (ball (0 : ℂ) 1)).toReal with hTAux2
  set ZeroDetectedByRelation := max (max compatLocus step2) (N * compatLocus) with hETBound
  set HasReductionWitness := max (max ZeroDetectedByRelation tFiltered) hOneMul with hTMul2
  have hBaseLe5 : compatLocus ≤ HasReductionWitness := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hStepLe7 : step2 ≤ HasReductionWitness := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hFunctionBoundLe : tFiltered ≤ HasReductionWitness := le_trans (le_max_right _ _) (le_max_left _ _)
  have hEnergyBoundLe : hOneMul ≤ HasReductionWitness := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with hEtaPrimeDef
  have hHalf : 0 < η' := by positivity
  have hRealization := ((hPhiEstimate N n C δ φ ρ HasReductionWitness hφ hρ η' hHalf).and (hConeEstimate N n C.toCone ρ HasReductionWitness hρ η' hHalf)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, hStepEq2⟩, hs⟩ := hRealization.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X B L hXPoly hadm hmax
  obtain ⟨baseMap, L', hEtaNonneg, hOneLeF, hSphereBound, hElim2⟩ := hTPow2 X B L hXPoly
  set X₁ : ℂ → ComplexVec N := fun z => exp (baseMap z) • X z with hX₁
  have hXStep : AnalyticOnNhd ℂ X (closedBall 0 1) := hXPoly.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2 := fun z hz => (hXPoly.1 z hz).1.1
  have hXOneAnalytic : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := hOneLeF.2.1.1
  have hXOnePeriod : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.periodPoints2 := fun z hz => (hOneLeF.1 z hz).1.1
  obtain ⟨stepWitness, hStepData3, hStepEstimate2⟩ := disc_rescaling_invariants formHeight2 hInitial4 C (δ := δ) hφ hXStep (e := fun z => exp (baseMap z))
    (fun z hz => (hEtaNonneg z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have hXOneBound : C.IsAdmissibleDisc x X₁ := stepWitness x ⟨c₀, hc₀⟩
  have hStructureMono : C.auxiliary_structure_of_components δ φ ε X ≤ C.auxiliary_structure_of_components δ φ ε X₁ := by
    simp only [MetricCone3.auxiliary_structure_of_components]
    have h3 : projectiveMetricSq (X₁ 0) (deriv X₁ 0) = projectiveMetricSq (X 0) (deriv X 0) := hStepEstimate2
    have h2 : C.weightedGreenEnergy δ φ X₁ = C.weightedGreenEnergy δ φ X := hStepData3
    rw [h3, h2]
    nlinarith [hElim2, hε]
  have heEstimate2 : ∀ Y, C.IsAdmissibleDisc x Y → C.auxiliary_structure_of_components δ φ ε Y ≤ C.auxiliary_structure_of_components δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, hbBound, hbF, hUniform, hB7⟩ := hDegreeEstimate X₁ B L' hOneLeF hSphereBound
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := hbBound.1
  have hTermNonneg15 : ∀ y : ComplexVec N, y ≠ 0 → ∀ V, 0 ≤ projectiveMetricSq y V := fun y hy V => ((hInitial4 N 0).2 y hy).2 V |>.2.1
  have hXOneNeZero : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (hXOnePeriod z hz).1
  have hALeMax : A₀ ≤ max A₀ 0 := le_max_left _ _
  have hAvoid3 : ∀ j, isBoundedAnalyticDisk HasReductionWitness (fun z => z • b z j) ∧ deriv (fun z => z • b z j) 0 = b 0 j := fun j =>
    ⟨boundedBy_mono (bounded_z_smul_and_deriv_zero hbBound j).1 hStepLe7, (bounded_z_smul_and_deriv_zero hbBound j).2⟩
  have hWeightEq3 : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, C.IsTangent2 (X₁ z) (z • b z j) := by
    intro j z hz i
    have := (hbF z hz).2.1 j.succ i
    simp only [Fin.cons_succ] at this
    rw [dotProduct_smul, this, smul_zero]
  have hConeDiscBound : C.IsBoundedDualFrame HasReductionWitness X₁ B L' := isGaussianWitness_mono hOneLeF hBaseLe5
  have hLifts : ∀ j, ∃ Y, C.IsRegularFamily ρ tFiltered X₁ (fun z => z • b z j) Y := fun j =>
    hT₄ X₁ B L' _ (isGaussianWitness_mono hOneLeF (le_max_left _ _)) (boundedBy_mono (bounded_z_smul_and_deriv_zero hbBound j).1 (le_max_right _ _))
      (by simp) (hWeightEq3 j)
  choose Y hY using hLifts
  have hYEq2 : ∀ j, C.IsRegularFamily ρ HasReductionWitness X₁ (fun z => z • b z j) (Y j) := fun j => disc_variation_bound_mono (hY j) hFunctionBoundLe
  have hNormLower2 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ZeroDetectedByRelation * ‖X₁ z‖ := fun z hz =>
    (one_le_mul_norm_of_isGaussianWitness hOneLeF z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hAnalyticCoeffs : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ hOneMul ∧
      energySecondVariation X₁ (fun z => z • b z j) a ≤
        (∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X₁ t) (t • b t j)) z 1) + 2 * max A₀ 0 * diskEnergy X₁ := by
    intro j
    refine hRatioMem4 X₁ (fun z => z • b z j) (max A₀ 0) (boundedBy_mono hOneLeF.2.1 ((le_max_left _ _).trans (le_max_left _ _)))
      (boundedBy_mono (bounded_z_smul_and_deriv_zero hbBound j).1 ((le_max_right _ _).trans (le_max_left _ _))) hNormLower2 ?_
    intro z hz
    refine ⟨hSphereBound z hz, ?_⟩
    have hNormOne11 : ‖z‖ = 1 := by simpa using hz
    have hInput5 := sphere_subset_closedBall hz
    rw [projective_form_smul, hNormOne11, one_pow, one_mul]
    refine le_trans ?_ ((hUniform z hz).2.1.trans hALeMax)
    exact Finset.single_le_sum (f := fun j => projectiveMetricSq (X₁ z) (b z j)) (fun i _ => hTermNonneg15 _ (hXOneNeZero z hInput5) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using hAnalyticCoeffs
  have hStep17 : ∀ j, projectiveMetricSq (X₁ 0) (b 0 j) ≤ Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • b z j)) 0 1 +
      2 * η' + ε * (energySecondVariation X₁ (fun z => z • b z j) (a j) + η') := by
    intro j
    obtain ⟨hIAux, hMemA⟩ := hsC X₁ B L' _ (Y j) hConeDiscBound (hAvoid3 j).1 (hYEq2 j)
    obtain ⟨heI, heAux3⟩ := hStepEq2 X₁ B L' _ (Y j) (a j) hConeDiscBound (hAvoid3 j).1 (hYEq2 j) (ha₁ j) ((ha₂ j).trans hEnergyBoundLe)
    have key := projective_form_le_of_average_bounds (y := X₁ 0) (W := deriv X₁ 0) (U := b 0 j) (G := C.auxiliary_structure_of_components δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le hIAux heI ?_ hMemA heAux3
    · simp only [MetricCone3.auxiliary_structure_of_components] at key
      have hSqrtLe4 : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (projectiveMetricSq (X₁ 0) (b 0 j) - (Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • b z j)) 0 1 +
          2 * η' + ε * (energySecondVariation X₁ (fun z => z • b z j) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have htMemBall : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨hYAux3, hNonneg10, hYNonneg, hYBound7⟩ := variation_slice_spec (hYEq2 j) htMemBall
    obtain ⟨hNormOne11, hz2, hz3⟩ := disc_rescaling_invariants formHeight2 hInitial4 C (δ := δ) hφ hYAux3 (e := fun z => exp (-t * a j z))
      (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp) (fun z _ => Complex.exp_ne_zero _) hNonneg10
    have hCoordHeight := hNormOne11 x ⟨exp (baseMap 0) * c₀, by rw [hYNonneg]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := heEstimate2 _ hCoordHeight
    simp only [MetricCone3.auxiliary_structure_of_components] at hg
    have e2 : C.weightedGreenEnergy δ φ (fun z => exp (-t * a j z) • Y j t z) = C.weightedGreenEnergy δ φ (Y j t) := hz2
    have e3 : projectiveMetricSq ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        projectiveMetricSq (X₁ 0) (deriv X₁ 0 + t • b 0 j) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, hYNonneg, hYBound7,
        (hAvoid3 j).2]
    rw [e2, e3] at hg
    simpa [MetricCone3.auxiliary_structure_of_components] using hg
  have hHeightBound9 := sum_circleAverage_tripleForm_le formHeight2 C (δ := δ) hφ hXOneAnalytic hba hXOnePeriod (fun z hz => (hUniform z hz).1)
  have hEBound := dirichletEnergy_nonneg X₁
  have hXBound5 : ∑ j, energySecondVariation X₁ (fun z => z • b z j) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + diskEnergy X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right hALeMax (by linarith : (0:ℝ) ≤ 1 + diskEnergy X₁), mul_nonneg hA₁ hEBound]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hStep17 j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • b z j)) 0 1 + 2 * η' +
      ε * (energySecondVariation X₁ (fun z => z • b z j) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • b z j)) 0 1 +
        ε * ∑ j, energySecondVariation X₁ (fun z => z • b z j) (a j) + n * ((2 + ε) * η') := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  rw [hsplit] at hS
  have hEpsMulX := mul_le_mul_of_nonneg_left hXBound5 hε.le
  have hExpMul : (2 * n + 1) * max A₀ 0 * (1 + diskEnergy X₁) ≤ (2 * n + 1) * max A₀ 0 * (1 + diskEnergy X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hEpsMulExp := mul_le_mul_of_nonneg_left hExpMul hε.le
  have hEtaNormBound : (n : ℝ) * ((2 + ε) * η') ≤ η := by
    have : (n : ℝ) * ((2 + ε) * η') = n / (n + 1) * η := by
      rw [hEtaPrimeDef]; field_simp
    rw [this]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hZeroAux : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hg0 : 0 < blockMinGram (Fin.cons (X₁ 0) (b 0) : Fin (n + 1) → ComplexVec N) :=
    ((hInitial4 N (n + 1)).1 _).2.1.2 (hbF 0 hZeroAux).2.2
  have hMAux8 := sub_sum_projective_form_le_log_gram hInitial4 (hXOneNeZero 0 hZeroAux) hg0
  have hLow4 := center_log_gram_le_weight_add_energy formHeight2 C hφ hXOneAnalytic hba hbF (fun z hz => ⟨hSphereBound z hz, (hUniform z hz).2.2⟩)
  have hcmp := disc_energy_zero_le_of_nonneg formHeight2 hInitial4 hSecondary C hδ hφ hXOneAnalytic hXOnePeriod
  have hPhi3 : φ (X₁ 0) = φ x := by
    have hc : c₀ ≠ 0 := by
      rintro rfl
      exact (hXC 0 hZeroAux).1 (by rw [hc₀, zero_smul])
    rw [show X₁ 0 = (exp (baseMap 0) * c₀) • x by simp only [X₁, hc₀, smul_smul]]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.weightedGreenEnergy δ φ X₁ = C.weightedGreenEnergy δ φ X := hStepData3
  rw [hPhi3] at hLow4
  have hfin : (n : ℝ) - ∑ j, projectiveMetricSq (X₁ 0) (b 0 j) ≤ φ x + C.weightedGreenEnergy δ φ X := by
    linarith [hMAux8, hLow4, hcmp, h2]
  linarith [hS, hHeightBound9, hEpsMulX, hEpsMulExp, hEtaNormBound, hfin]

end ArithmeticCore.Hyperbolic2
