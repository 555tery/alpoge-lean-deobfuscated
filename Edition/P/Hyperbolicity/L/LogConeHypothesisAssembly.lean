/- Reading edition
Combines the supplied hypotheses to establish a step parameterized by the ambient
dimension, cone dimension, cone data and a real parameter.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.P.ProjectiveFormCircleAverages
import P.Hyperbolicity.A.AnalyticConeDiscBoundsAndVariations
import P.Hyperbolicity.L.LogGramAndBoundaryFormEstimates
import P.Hyperbolicity.D.DiscEnergyScalingAndCenterEstimate

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2

open ArithmeticCore.Hyperbolic2.ProjectiveFormAverages (projective_form_le_of_average_bounds projective_form_smul)
open ArithmeticCore.Hyperbolic2.AnalyticConeDiscBoundsAndVariations (boundedBy_mono isGaussianWitness_mono disc_variation_bound_mono one_le_mul_norm_of_isGaussianWitness dirichletEnergy_nonneg
  variation_slice_spec)
open ArithmeticCore.Hyperbolic2.GramAndBoundaryEstimates (sub_sum_projective_form_le_log_gram)
open ArithmeticCore.Hyperbolic2.Log2.DiscEnergyEstimates (mono16 disc_bound_component analyticOnNhd_eval_combination deriv_id_smul_at_zero
  pair_point_condition_smul)

theorem assemble_log_cone_step : NearMaximizerWeightLowerBoundStep := by
  intro _ hSecondary hInitial4 hIdem3 hGSize hConeEstimate hChooseBound hPairing2 formHeight2 hFirstStep hGrowth9 product_le_saturatedFamily hPhiEstimate N n C δ φ hδ hsup
  have hφ : isScaleInvariantSmooth φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := hGrowth9 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  have hALeMax : A₀ ≤ max A₀ 0 := le_max_left _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨compatLocus, hTPow2⟩ := hGSize N n C.toCone T
  obtain ⟨shift_invariant_of_le, hTRpow⟩ := hFirstStep N n C.toPair (max T compatLocus)
  obtain ⟨BoxTagIndex, hDegreeEstimate⟩ := hA₀ shift_invariant_of_le
  obtain ⟨ρ, hρ, tFiltered, hT₄⟩ := product_le_saturatedFamily N n C.toPair (max shift_invariant_of_le BoxTagIndex)
  obtain ⟨hOneMul, hRatioMem4⟩ := hChooseBound N (max (max compatLocus (N * compatLocus)) tFiltered)
  set HasReductionWitness := max (max (max compatLocus shift_invariant_of_le) tFiltered) hOneMul with hTMul2
  have hBaseLe5 : compatLocus ≤ HasReductionWitness := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hShiftLe2 : shift_invariant_of_le ≤ HasReductionWitness := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hFunctionBoundLe : tFiltered ≤ HasReductionWitness := le_trans (le_max_right _ _) (le_max_left _ _)
  have hEnergyBoundLe : hOneMul ≤ HasReductionWitness := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with hEtaPrimeDef
  have hHalf : 0 < η' := by positivity
  have hRealization := ((hPhiEstimate N n C δ φ ρ HasReductionWitness hφ hρ η' hHalf).and (hConeEstimate N n C.toCone ρ HasReductionWitness hρ η' hHalf)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, hStepEq2⟩, hs⟩ := hRealization.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X c L B M v hCoordNondeg hXPoly hadm hvol hmax
  obtain ⟨baseMap, M', hEtaNonneg, hOneLeF, hSphereBound, hElim2⟩ := hTPow2 X B M hXPoly
  set X₁ : ℂ → ComplexVec N := fun z => exp (baseMap z) • X z with hX₁
  obtain ⟨L', hL'⟩ := hTRpow X c L baseMap B M B M' (mono16 hCoordNondeg (le_max_left _ _)) hEtaNonneg
    (isGaussianWitness_mono hXPoly (le_max_left _ _)) (isGaussianWitness_mono hOneLeF (le_max_right _ _))
  have hXStep : AnalyticOnNhd ℂ X (closedBall 0 1) := hXPoly.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2 := fun z hz => (hXPoly.1 z hz).1.1
  have hXOneAnalytic : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := hOneLeF.2.1.1
  have hXOnePeriod : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.periodPoints2 := fun z hz => (hOneLeF.1 z hz).1.1
  obtain ⟨stepWitness, hStepData3, hStepEstimate2⟩ := DiscEnergyEstimates.disc_rescaling_invariants formHeight2 hInitial4 hIdem3 hPairing2 C (δ := δ) hφ hXStep
    (e := fun z => exp (baseMap z)) (fun z hz => (hEtaNonneg z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC hadm.1.2
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have hXOneBound : C.IsAdmissibleDisc x X₁ := stepWitness x ⟨c₀, hc₀⟩
  have hXMem5 : ∀ z ∈ ball (0 : ℂ) 1, X₁ z ∈ C.openLocus := hXOneBound.1.2
  have hStructureMono : C.auxiliary_structure_of_components δ φ ε X ≤ C.auxiliary_structure_of_components δ φ ε X₁ := by
    simp only [MetricCone3.auxiliary_structure_of_components]
    have h3 : projectiveMetricSq (X₁ 0) (deriv X₁ 0) = projectiveMetricSq (X 0) (deriv X 0) := hStepEstimate2
    have h2 : C.weightedGreenEnergy δ φ X₁ = C.weightedGreenEnergy δ φ X := hStepData3
    rw [h3, h2]
    nlinarith [hElim2, hε]
  have heEstimate2 : ∀ Y, C.IsAdmissibleDisc x Y → C.auxiliary_structure_of_components δ φ ε Y ≤ C.auxiliary_structure_of_components δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, hbBound, hB7, hUniform, hbF⟩ := hDegreeEstimate X₁ c L' hL' hSphereBound
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := hbBound.1
  have hbja : ∀ j, AnalyticOnNhd ℂ (fun z => b z j) (closedBall 0 1) := fun j z hz =>
    analyticAt_pi_iff.1 (hba z hz) j
  set w : Fin n → ℂ → ComplexVec N := fun j z => evalFieldCombination C.field (X₁ z) (b z j) with hw
  have hwa : ∀ j, AnalyticOnNhd ℂ (w j) (closedBall 0 1) := fun j => analyticOnNhd_eval_combination C.field hXOneAnalytic (hbja j)
  have hTermNonneg15 : ∀ y : ComplexVec N, y ≠ 0 → ∀ V, 0 ≤ projectiveMetricSq y V := fun y hy V => ((hInitial4 N 0).2 y hy).2 V |>.2.1
  have hXOneNeZero : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (hXOnePeriod z hz).1
  have hZeroAux : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hLifts : ∀ j, isBoundedAnalyticDisk tFiltered (fun z => z • w j z) ∧ ∃ Y, C.IsRegularFamily ρ tFiltered X₁ (fun z => z • w j z) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.openLocus → Y t z ∈ C.openLocus := fun j =>
    hT₄ X₁ c L' (fun z => b z j) (mono16 hL' (le_max_left _ _))
      (boundedBy_mono (disc_bound_component hbBound j) (le_max_right _ _))
  have hAvoid3 : ∀ j, isBoundedAnalyticDisk tFiltered (fun z => z • w j z) := fun j => (hLifts j).1
  have hExistsY := fun j => (hLifts j).2
  choose Y hY hYMem28 using hExistsY
  have hAuxEq6 : ∀ j, deriv (fun z => z • w j z) 0 = w j 0 := fun j =>
    deriv_id_smul_at_zero ((hwa j 0 hZeroAux).differentiableAt)
  have hYEq2 : ∀ j, C.IsRegularFamily ρ HasReductionWitness X₁ (fun z => z • w j z) (Y j) := fun j => disc_variation_bound_mono (hY j) hFunctionBoundLe
  have hVx : ∀ j, isBoundedAnalyticDisk HasReductionWitness (fun z => z • w j z) := fun j => boundedBy_mono (hAvoid3 j) hFunctionBoundLe
  have hNormLower2 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ max (max compatLocus (N * compatLocus)) tFiltered * ‖X₁ z‖ := fun z hz =>
    (one_le_mul_norm_of_isGaussianWitness hOneLeF z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))
  have hAnalyticCoeffs : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ hOneMul ∧
      energySecondVariation X₁ (fun z => z • w j z) a ≤
        (∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X₁ t) (t • w j t)) z 1) + 2 * max A₀ 0 * diskEnergy X₁ := by
    intro j
    refine hRatioMem4 X₁ (fun z => z • w j z) (max A₀ 0)
      (boundedBy_mono hOneLeF.2.1 ((le_max_left _ _).trans (le_max_left _ _))) (boundedBy_mono (hAvoid3 j) (le_max_right _ _))
      hNormLower2 ?_
    intro z hz
    refine ⟨hSphereBound z hz, ?_⟩
    have hzNorm : ‖z‖ = 1 := by simpa using hz
    have hInput5 := sphere_subset_closedBall hz
    rw [projective_form_smul, hzNorm, one_pow, one_mul]
    refine le_trans ?_ ((hUniform z hz).2.1.trans hALeMax)
    exact Finset.single_le_sum (f := fun j => projectiveMetricSq (X₁ z) (w j z)) (fun i _ => hTermNonneg15 _ (hXOneNeZero z hInput5) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using hAnalyticCoeffs
  have hStep17 : ∀ j, projectiveMetricSq (X₁ 0) (w j 0) ≤ Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • w j z)) 0 1 +
      2 * η' + ε * (energySecondVariation X₁ (fun z => z • w j z) (a j) + η') := by
    intro j
    obtain ⟨hIAux, hMemA⟩ := hsC X₁ c L' _ (Y j) (mono16 hL' hShiftLe2) (hVx j) (hYEq2 j)
    obtain ⟨heI, heAux3⟩ := hStepEq2 X₁ B M' _ (Y j) (a j) (isGaussianWitness_mono hOneLeF hBaseLe5) (hVx j) (hYEq2 j) (ha₁ j)
      ((ha₂ j).trans hEnergyBoundLe)
    have key := projective_form_le_of_average_bounds (y := X₁ 0) (W := deriv X₁ 0) (U := w j 0) (G := C.auxiliary_structure_of_components δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le hIAux heI ?_ hMemA heAux3
    · simp only [MetricCone3.auxiliary_structure_of_components] at key
      have hSqrtLe4 : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (projectiveMetricSq (X₁ 0) (w j 0) - (Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • w j z)) 0 1 +
          2 * η' + ε * (energySecondVariation X₁ (fun z => z • w j z) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have htMemBall : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨hYAux3, hNonneg10, hYNonneg, hYBound7⟩ := variation_slice_spec (hYEq2 j) htMemBall
    obtain ⟨hzNorm, hz2, hz3⟩ := DiscEnergyEstimates.disc_rescaling_invariants formHeight2 hInitial4 hIdem3 hPairing2 C (δ := δ) hφ hYAux3
      (e := fun z => exp (-t * a j z)) (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp)
      (fun z _ => Complex.exp_ne_zero _) hNonneg10
      (fun z hz => hYMem28 j t htMemBall z (ball_subset_closedBall hz) (hXMem5 z hz))
    have hCoordHeight := hzNorm x ⟨exp (baseMap 0) * c₀, by rw [hYNonneg]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := heEstimate2 _ hCoordHeight
    simp only [MetricCone3.auxiliary_structure_of_components] at hg
    have e2 : C.weightedGreenEnergy δ φ (fun z => exp (-t * a j z) • Y j t z) = C.weightedGreenEnergy δ φ (Y j t) := hz2
    have e3 : projectiveMetricSq ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        projectiveMetricSq (X₁ 0) (deriv X₁ 0 + t • w j 0) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, hYNonneg, hYBound7,
        hAuxEq6 j]
    rw [e2, e3] at hg
    simpa [MetricCone3.auxiliary_structure_of_components] using hg
  have hHeightBound9 := DiscEnergyEstimates.sum_circleAverage_tripleForm_le formHeight2 C (δ := δ) hφ hXOneAnalytic (b := fun z j => w j z)
    (fun z hz => analyticAt_pi_iff.2 fun j => hwa j z hz) hXOnePeriod (fun z hz => (hUniform z hz).1)
  have hEBound := dirichletEnergy_nonneg X₁
  have hXBound5 : ∑ j, energySecondVariation X₁ (fun z => z • w j z) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + diskEnergy X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hF : ∑ j, ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X₁ t) (t • w j t)) z 1 ≤ A₀ * (1 + diskEnergy X₁) :=
      hbF
    nlinarith [mul_le_mul_of_nonneg_right hALeMax (by linarith : (0:ℝ) ≤ 1 + diskEnergy X₁), mul_nonneg hA₁ hEBound]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hStep17 j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • w j z)) 0 1 + 2 * η' +
      ε * (energySecondVariation X₁ (fun z => z • w j z) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • w j z)) 0 1 +
        ε * ∑ j, energySecondVariation X₁ (fun z => z • w j z) (a j) + n * ((2 + ε) * η') := by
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
  have hNonneg6 : C.IsPolyBasis (X₁ 0) (b 0) := hB7 0 hZeroAux
  have hfr : C.IsFrame2 (X₁ 0) (Fin.cons (X₁ 0) fun j => w j 0) :=
    ((hPairing2 N n C.toPair (X₁ 0) (hXOnePeriod 0 hZeroAux)).2.1 (b 0) hNonneg6).2.1 (hXMem5 0 (by simp))
  have hg0 : 0 < blockMinGram (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → ComplexVec N) :=
    ((hInitial4 N (n + 1)).1 _).2.1.2 hfr.2.2
  have hgEq : 0 < blockMinGram (C.valueFrame (X₁ 0) (b 0)) := ((hInitial4 C.P (n + 1)).1 _).2.1.2 hNonneg6.2
  have hc : c₀ ≠ 0 := by
    rintro rfl
    exact (hXC 0 hZeroAux).1 (by rw [hc₀, zero_smul])
  have hα : X₁ 0 = (exp (baseMap 0) * c₀) • x := by simp only [X₁, hc₀, smul_smul]
  have hXPair : C.SlopeInequality2 (X₁ 0) v := by
    rw [hα]; exact pair_point_condition_smul hvol (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have hnNonneg : 0 < normSq2 (X₁ 0) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hXOneNeZero 0 hZeroAux)
    unfold normSq2
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X₁ 0 j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hV := hXPair (b 0)
  have hLogV : Real.log (blockMinGram (C.valueFrame (X₁ 0) (b 0))) ≤
      v + ((n + 1) * C.k : ℕ) * Real.log (normSq2 (X₁ 0)) +
        Real.log (blockMinGram (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → ComplexVec N)) := by
    have := Real.log_le_log hgEq hV
    rwa [Real.log_mul (by positivity) hg0.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow] at this
  have hMAux8 := sub_sum_projective_form_le_log_gram hInitial4 (hXOneNeZero 0 hZeroAux) hg0
  have hLow4 := DiscEnergyEstimates.center_log_gram_le_weight_add_energy formHeight2 C hφ hXOneAnalytic hba hB7 (fun z hz => ⟨hSphereBound z hz, (hUniform z hz).2.2⟩)
  have hcmp := DiscEnergyEstimates.disc_energy_zero_le_of_nonneg formHeight2 hInitial4 hSecondary C hδ hφ hXOneAnalytic hXOnePeriod
  have hPhi3 : φ (X₁ 0) = φ x := by
    rw [hα]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.weightedGreenEnergy δ φ X₁ = C.weightedGreenEnergy δ φ X := hStepData3
  rw [hPhi3] at hLow4
  have hk : ((((n + 1) * C.k : ℕ) : ℝ)) = (n + 1) * C.k := by push_cast; ring
  rw [hk] at hLogV
  have hfin : (n : ℝ) - ∑ j, projectiveMetricSq (X₁ 0) (w j 0) ≤ φ x + C.weightedGreenEnergy δ φ X + v := by
    linarith [hMAux8, hLow4, hcmp, h2, hLogV]
  linarith [hS, hHeightBound9, hEpsMulX, hEpsMulExp, hEtaNormBound, hfin]

end ArithmeticCore.Hyperbolic2.Log2
