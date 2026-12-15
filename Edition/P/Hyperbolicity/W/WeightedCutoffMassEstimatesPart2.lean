/- Reading edition
Combines smooth cutoffs, finite ball coverings and scale choices to bound weighted
antiholomorphic derivative energy while retaining a lower bound on weighted mass.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.V.ViscosityMongeAmperePsh
import P.Hyperbolicity.B.BallCoveringByRescaling
import P.Hyperbolicity.R.RescaledPeakSection
import P.Hyperbolicity.S.SmoothCutoffDbarEstimate
import P.Hyperbolicity.R.RescaledPlurisubharmonicMassEstimatePart2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

variable {n : ℕ}

private lemma levi_form_const_mul (hL : leviFormCalculus) {f : ComplexVec n → ℝ} {z : ComplexVec n} (m : ℝ)
    (hf : ContDiffAt ℝ 2 f z) (u : ComplexVec n) : leviForm2 (fun x => m * f x) z u = m * leviForm2 f z u := by
  have h := hL.2.2.1 (ComplexVec n) (fun t => m * t) f z u hf (by fun_prop)
  have h1 : deriv (fun t : ℝ => m * t) = fun _ => m := by
    funext t; simp
  rw [h1] at h
  rw [show (fun x => m * f x) = (fun t => m * t) ∘ f from rfl, h]
  simp

private lemma plurisubharmonic_const_mul_mono {Ω Ω' : Set (ComplexVec n)} {w : ComplexVec n → ℝ} {m : ℝ} (hw : isPlurisubharmonic Ω w)
    (hSubset50 : Ω' ⊆ Ω) (hm : 0 ≤ m) : isPlurisubharmonic Ω' (fun z => m * w z) := by
  obtain ⟨⟨hUSC, hlb⟩, hIntegralZero⟩ := hw
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun y v hWitness => ?_⟩
  · exact (continuous_const_mul m).continuousAt.comp_upperSemicontinuousWithinAt
      ((hUSC x (hSubset50 hx)).mono hSubset50) (fun a b hab => mul_le_mul_of_nonneg_left hab hm)
  · obtain ⟨b, hb⟩ := hlb y (hSubset50 hy)
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm⟩
  · have h := hIntegralZero y v (fun ζ hζ => hSubset50 (hWitness ζ hζ))
    have h2 : Real.circleAverage (fun ζ => m * w (y + ζ • v)) 0 1 =
        m * Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1 :=
      Real.circleAverage_smul (a := m) (f := fun ζ => w (y + ζ • v))
    rw [h2]
    exact mul_le_mul_of_nonneg_left h hm

private lemma lintegral_le_of_finite_ball_cover {N : ℕ} {f : ComplexVec n → ENNReal} {B : Set (ComplexVec n)}
    {p : Fin N → ComplexVec n} {t : ℝ} {M : ENNReal} (hp : B ⊆ ⋃ j, ball (p j) t)
    (hloc : ∀ j, (B ∩ ball (p j) t).Nonempty → ∫⁻ z in B ∩ ball (p j) t, f z ≤ M) :
    ∫⁻ z in B, f z ≤ N * M := by
  calc ∫⁻ z in B, f z ≤ ∫⁻ z in ⋃ j, B ∩ ball (p j) t, f z := lintegral_mono_set fun z hz => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hp hz)
          exact mem_iUnion.2 ⟨j, hz, hj⟩
    _ ≤ ∑' j, ∫⁻ z in B ∩ ball (p j) t, f z := lintegral_iUnion_le _ _
    _ = ∑ j, ∫⁻ z in B ∩ ball (p j) t, f z := tsum_fintype _
    _ ≤ ∑ _j : Fin N, M := Finset.sum_le_sum fun j _ => by
          by_cases hNonzero : (B ∩ ball (p j) t).Nonempty
          · exact hloc j hNonzero
          · rw [not_nonempty_iff_eq_empty.1 hNonzero, Measure.restrict_empty, lintegral_zero_measure]
            exact zero_le
    _ = N * M := by simp

private lemma exists_cutoff_with_weighted_bounds (hH : holomorphicMeanValueAndMontel) {χ : ComplexVec n → ℝ} {δ K : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ z ∈ ball 0 δ, χ z = 1) (hsupp : tsupport χ ⊆ closedBall 0 (1 / 2))
    (hK : ∀ z, ‖fderiv ℝ χ z‖ ≤ K) {U : Set (ComplexVec n)} {y : ComplexVec n} {H : ComplexVec n → ℂ}
    {W V : ComplexVec n → ℝ} {s R C : ℝ} (hs : 0 < s) (hR : 4 ≤ R) (hOneLeDeltaR : 1 ≤ δ * R) (hC : 0 ≤ C)
    (hU : closedBall y (R * s / 2) ⊆ U) (hDiffOn6 : DifferentiableOn ℂ H (ball y (R * s)))
    (hLowerBound38 : ENNReal.ofReal (s ^ (2 * n)) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-V z)))
    (hUpperBound30 : ∀ z ∈ ball y ((R - 1) * s), δ * R * s ≤ ‖z - y‖ → ‖H z‖ ^ 2 * Real.exp (-V z) ≤ C)
    (hWV : ∀ z ∈ ball y (R * s), W z ≤ V z) :
    ∃ g : ComplexVec n → ℂ, isTestFunctionOn U g ∧ tsupport g ⊆ closedBall y (R * s / 2) ∧
      mass2 U (fun z => normSq2 fun j => wirtingerDbar g z (restrictToVar j)) W ≤
        ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2) *
          ∫⁻ z in ball y (R * s), ENNReal.ofReal (Real.exp (V z - W z)) ∧
      ENNReal.ofReal (s ^ (2 * n)) ≤ mass2 U (fun z => ‖g z‖ ^ 2) W := by
  have hRsPos : 0 < R * s := by positivity
  have hHLocal : AnalyticOnNhd ℂ H (ball y (R * s)) := ((hH n _ isOpen_ball).1 H hDiffOn6).1
  obtain ⟨hSign5, hGEq5, hDifferentiable5, hgEq5, hgd⟩ := BumpCutoffDbarEstimate.cutoff_mul_analytic_properties hχ h1 hsupp hK hRsPos hHLocal
  refine ⟨fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z, ⟨hSign5, hGEq5, hDifferentiable5.trans hU⟩, hDifferentiable5, ?_, ?_⟩
  · have hQNonneg : 0 ≤ n * K ^ 2 * C / (R * s) ^ 2 := by positivity
    have hPointwise24 : ∀ z, ENNReal.ofReal ((normSq2 fun j => wirtingerDbar (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z
        (restrictToVar j)) * Real.exp (-W z)) ≤ (ball y (R * s)).indicator
          (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z := by
      intro z
      have hnb := hgd z
      split_ifs at hnb with hDist22
      · have hzb : z ∈ ball y (R * s) := by
          rw [mem_ball, dist_eq_norm]; linarith [hDist22.2]
        rw [indicator_of_mem hzb]
        apply ENNReal.ofReal_le_ofReal
        have hzProp : z ∈ ball y ((R - 1) * s) := by
          rw [mem_ball, dist_eq_norm]
          linarith [hDist22.2, mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]
        have hOneLeH := hUpperBound30 z hzProp (by rw [mul_assoc]; exact hDist22.1)
        have hsplit : Real.exp (-W z) = Real.exp (-V z) * Real.exp (V z - W z) := by
          rw [← Real.exp_add]; ring_nf
        calc (normSq2 fun j => wirtingerDbar (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z (restrictToVar j)) *
              Real.exp (-W z) ≤ (n * K ^ 2 / (R * s) ^ 2 * ‖H z‖ ^ 2) * Real.exp (-W z) :=
              mul_le_mul_of_nonneg_right hnb (Real.exp_pos _).le
          _ = n * K ^ 2 / (R * s) ^ 2 * (‖H z‖ ^ 2 * Real.exp (-V z)) * Real.exp (V z - W z) := by
              rw [hsplit]; ring
          _ ≤ n * K ^ 2 / (R * s) ^ 2 * C * Real.exp (V z - W z) := by gcongr
          _ = n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z) := by ring
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hnb (Real.exp_pos _).le)]
        exact zero_le
    simp only [mass2]
    calc _ ≤ ∫⁻ z in U, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          lintegral_mono fun z => hPointwise24 z
      _ ≤ ∫⁻ z, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in ball y (R * s), ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z)) :=
          lintegral_indicator measurableSet_ball _
      _ = _ := by
          simp_rw [ENNReal.ofReal_mul hQNonneg]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · simp only [mass2]
    have hsub : ball y s ⊆ U := fun x hx => hU (ball_subset_closedBall
      (ball_subset_ball (by linarith [mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]) hx))
    refine hLowerBound38.trans ((setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans
      (lintegral_mono_set hsub))
    apply ENNReal.ofReal_le_ofReal
    have hzs : dist z y < s := hz
    have hMemBall7 : z ∈ ball y (δ * (R * s)) := by
      rw [mem_ball]
      calc dist z y < s := hzs
        _ ≤ δ * R * s := le_mul_of_one_le_left hs.le hOneLeDeltaR
        _ = δ * (R * s) := by ring
    have hzStep : z ∈ ball y (R * s) := by
      rw [mem_ball]; linarith [mul_pos (by linarith : (0 : ℝ) < R - 1) hs]
    rw [hgEq5 z hMemBall7]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hWV z hzStep))) (sq_nonneg _)

private lemma rescaled_cutoff_energy_lt2 {cardCover Q N C₂ τ R σ s m : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hms : m * s ^ 2 = σ ^ 2) (hMainBound11 : cardCover * Q * N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2) :
    cardCover * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) < τ * m * s ^ (2 * n) := by
  have e1 : cardCover * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) =
      (cardCover * Q * N * 4 ^ n * C₂) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [mul_pow 2 s, pow_mul (2 : ℝ) 2 n]
    field_simp
    ring
  have e2 : τ * m * s ^ (2 * n) = (τ * R ^ 2 * σ ^ 2) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [← hms]
    field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right hMainBound11 (by positivity)

private lemma exists_gaussian_decay_parameters (hn : 0 < n) {Y β σ c' D δ : ℝ} (hY : 0 ≤ Y) (hβ : 0 < β) (hσ : 0 < σ)
    (hc' : 0 < c') (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∃ R τ : ℝ, 4 ≤ R ∧ 1 ≤ δ * R ∧ 0 < τ ∧ τ ≤ 1 ∧ τ * (R * σ) ^ 2 ≤ 4 ∧
      D * τ * (R * σ) ^ (2 * n) ≤ c' ∧
      Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) < τ * R ^ 2 * σ ^ 2 := by
  obtain ⟨E, hEEq⟩ : ∃ E : ℝ, E = min 1 (min (4 / σ ^ 2) (c' / (D * σ ^ (2 * n)))) := ⟨_, rfl⟩
  have hENonneg : 0 < E := by
    rw [hEEq]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨A, hADef⟩ : ∃ A : ℝ, A = Y * 5 ^ (2 * n) := ⟨_, rfl⟩
  obtain ⟨R, hRA, hParts2⟩ : ∃ R : ℝ, A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 ∧
      max 4 (1 / δ) ≤ R := by
    have hlim : Tendsto (fun R : ℝ => A * R ^ (4 * n) * Real.exp (-β * R ^ 2)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * n : ℕ) : ℝ) β hβ
      have h2 : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have h3 := (h1.comp h2).const_mul A
      rw [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards with R
      show A * ((R ^ 2) ^ ((2 * n : ℕ) : ℝ) * Real.exp (-β * R ^ 2)) = _
      rw [Real.rpow_natCast]
      ring
    exact ((hlim.eventually (gt_mem_nhds (by positivity))).and (eventually_ge_atTop _)).exists
  have hFourLeR : 4 ≤ R := (le_max_left _ _).trans hParts2
  have hRPos26 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hOneLeDeltaR : 1 ≤ δ * R := by
    have h : 1 / δ ≤ R := (le_max_right _ _).trans hParts2
    rw [div_le_iff₀ hδ] at h
    linarith
  have hRSigmaPos : 0 < R * σ := mul_pos hRPos26 hσ
  refine ⟨R, min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))), hFourLeR, hOneLeDeltaR,
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ 4 / (R * σ) ^ 2)
      (sq_nonneg (R * σ))
    rwa [div_mul_cancel₀ _ (by positivity)] at h
  · have h := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ c' / (D * (R * σ) ^ (2 * n)))
      (by positivity : (0 : ℝ) ≤ D * (R * σ) ^ (2 * n))
    rw [mul_div_cancel₀ _ (by positivity)] at h
    linarith
  · set τ := min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) with hTauDef2
    have hOneLeRPow : 1 ≤ R ^ (2 * n) := one_le_pow₀ hR1
    have hSqBound : R ^ 2 ≤ R ^ (2 * n) := pow_le_pow_right₀ hR1 (by omega)
    have hE4 : E ≤ τ * R ^ (2 * n) := by
      rw [hEEq, hTauDef2, min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
      refine min_le_min (by linarith) (min_le_min ?_ (le_of_eq ?_))
      · rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 4 / σ ^ 2 * (R ^ 2 * σ ^ 2) = 4 * R ^ 2 := by field_simp
        rw [this]
        linarith
      · rw [mul_pow]
        field_simp
    have he0 := (Real.exp_pos (-β * R ^ 2)).le
    have hPowerBound2 : (2 * (2 * R) + 3) ^ (2 * n) ≤ 5 ^ (2 * n) * R ^ (2 * n) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hX3 : Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) ≤
        A * R ^ (2 * n) * Real.exp (-β * R ^ 2) := by
      rw [hADef]
      have := mul_le_mul_of_nonneg_left hPowerBound2 hY
      nlinarith
    have h4 : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) < τ * σ ^ 2 * R ^ (2 * n) := by
      have e : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) =
          A * R ^ (4 * n) * Real.exp (-β * R ^ 2) := by ring
      rw [e]
      calc A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 := hRA
        _ ≤ τ * R ^ (2 * n) * σ ^ 2 := mul_le_mul_of_nonneg_right hE4 (sq_nonneg σ)
        _ = τ * σ ^ 2 * R ^ (2 * n) := by ring
    have h5 := lt_of_mul_lt_mul_right h4 (by positivity)
    have hTauPos3 : 0 < τ := lt_min one_pos (lt_min (by positivity) (by positivity))
    have h6 : τ * σ ^ 2 ≤ τ * R ^ 2 * σ ^ 2 := by
      have : 1 ≤ R ^ 2 := one_le_pow₀ hR1
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ τ * σ ^ 2)
      nlinarith
    linarith

set_option maxHeartbeats 800000 in
theorem weighted_cutoff_construction_step : JointBaseConsequenceStep := by
  intro hL hH hP hS3 hDLe2 hPairNondeg hG3 hEqI hPRelation hHeightSum n y₀ r b c w hn hr hc hw hb hd
  have hPhiAdmissible : isPlurisubharmonic (ball y₀ r) w := ViscosityMongeAmperePsh.psh_of_viscosity_mongeAmpere hP isOpen_ball hw hc hd
  obtain ⟨⟨ρ, hρ⟩, hOpenEstimate⟩ := hS3 n
  have hBallEstimate := hOpenEstimate (ball y₀ r) w ρ isOpen_ball hPhiAdmissible hρ
  obtain ⟨Λ₀, hG⟩ := hG3 n y₀ r b w ρ hr hPhiAdmissible hb hρ
  generalize hGoodSet : {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100), convolve ρ s w y ≤ w y + Λ₀ * s ^ 2 ∧
    ∀ z ∈ ball y (10 * s), leviTrace (convolve ρ s w) z ≤ Λ₀} = G at hG
  have hGAux2 : ∀ a ∈ G, a ∈ ball y₀ (r / 2) ∧ ∀ s ∈ Ioo 0 (r / 100),
      convolve ρ s w a ≤ w a + Λ₀ * s ^ 2 ∧ ∀ z ∈ ball a (10 * s), leviTrace (convolve ρ s w) z ≤ Λ₀ := by
    intro a ha
    rw [← hGoodSet] at ha
    exact ha
  obtain ⟨Λ, hLambdaDef⟩ : ∃ Λ : ℝ, Λ = max Λ₀ 1 := ⟨_, rfl⟩
  have hLambdaLower : 1 ≤ Λ := hLambdaDef ▸ le_max_right _ _
  have hLambdaLe : Λ₀ ≤ Λ := hLambdaDef ▸ le_max_left _ _
  have hLambdaNonneg : 0 < Λ := by linarith
  obtain ⟨l, hlDef⟩ : ∃ l : ℝ, l = c / Λ ^ (n - 1) := ⟨_, rfl⟩
  have hLowerBound : 0 < l := by rw [hlDef]; positivity
  have hSpec10 : ∀ s > (0 : ℝ), ∀ z, closedBall z s ⊆ ball y₀ r → leviTrace (convolve ρ s w) z ≤ Λ →
      ContDiffAt ℝ ∞ (convolve ρ s w) z ∧ w z ≤ convolve ρ s w z ∧
      ∀ u, l * normSq2 u ≤ leviForm2 (convolve ρ s w) z u ∧ leviForm2 (convolve ρ s w) z u ≤ Λ * normSq2 u := by
    intro s hs z hz hDistLe38
    obtain ⟨hcd, hle, -⟩ := hBallEstimate.2 s hs z hz
    have hDetAux4 := hDLe2 n (ball y₀ r) w ρ c isOpen_ball hw hd hρ s hs z hz
    obtain ⟨h1, h2⟩ := hPairNondeg n _ z c hc (hcd.of_le (by simp)) hDetAux4
    refine ⟨hcd, hle, fun u => ⟨hlDef ▸ h2 Λ hDistLe38 u, (h1 u).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right hDistLe38 (Finset.sum_nonneg fun j _ => by positivity)
  obtain ⟨κ, hκ, C₂, hE⟩ := hEqI n
  obtain ⟨σ, hSigmaDef⟩ : ∃ σ : ℝ, σ = min 1 (κ / (Λ * (1 + 64 * n))) := ⟨_, rfl⟩
  have hSigma : 0 < σ := by rw [hSigmaDef]; exact lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := hSigmaDef ▸ min_le_left _ _
  have hSigmaKappa : Λ * σ ^ 2 * (1 + 64 * n) ≤ κ := by
    have h1 : σ ^ 2 ≤ σ := by nlinarith
    have h3 : 0 < Λ * (1 + 64 * n) := by positivity
    have h2 : σ ≤ κ / (Λ * (1 + 64 * n)) := hSigmaDef ▸ min_le_right _ _
    rw [le_div_iff₀ h3] at h2
    calc Λ * σ ^ 2 * (1 + 64 * n) = σ ^ 2 * (Λ * (1 + 64 * n)) := by ring
      _ ≤ σ * (Λ * (1 + 64 * n)) := mul_le_mul_of_nonneg_right h1 h3.le
      _ ≤ κ := h2
  obtain ⟨C₁, hC₁⟩ := hPRelation n (σ ^ 2 * l) (σ ^ 2 * Λ) hn (by positivity)
  obtain ⟨χ, δ, hδ, hDeltaBound10, hχ, -, h1, hsupp, hK⟩ := BumpCutoffDbarEstimate.exists_smooth_bump_function n
  obtain ⟨c', hc', hDerivRatioTwo⟩ := hHeightSum n G hG
  intro cardCover
  have hβ : 0 < σ ^ 2 * l * δ ^ 2 / 8 := by positivity
  obtain ⟨R, τ, hFourLeR, hOneLeDeltaR, hTauPos3, hτ1, hTauQuarter, hTauAux, hMainBound11⟩ := exists_gaussian_decay_parameters hn
    (Y := cardCover * (n * hDeltaBound10 ^ 2 * max C₁ 0) * 4 ^ n * C₂) (D := cardCover + 1) (by positivity) hβ hSigma hc'
    (by have := cardCover.2; linarith) hδ
  have hRPos26 : 0 < R := by linarith
  obtain ⟨N, hN, hcov⟩ := BallCoveringByRescaling.exists_uniform_ball_cover_card_le n (2 * R) (by linarith)
  refine ⟨τ, ⟨hTauPos3, hτ1⟩, ?_⟩
  have hOff2 : Tendsto (fun m : ℕ => σ / √(m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hRs : Tendsto (fun m : ℕ => R * (σ / √(m : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using hOff2.const_mul R
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have h : (0 : ℝ) < m := by exact_mod_cast hm
      exact mul_pos hRPos26 (div_pos hSigma (Real.sqrt_pos.2 h))
  have hθ : 0 < min (r / 100) (r / (2 * (R + 11))) := lt_min (by positivity) (by positivity)
  filter_upwards [hRs.eventually (hDerivRatioTwo (1 / (2 * R)) (by positivity)), hOff2.eventually (gt_mem_nhds hθ),
    eventually_ge_atTop 1] with m hSigmaLe9 hSigmaLt2 hm1
  generalize hScale42 : σ / √(m : ℝ) = s at hSigmaLe9 hSigmaLt2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs0 : 0 < s := hScale42 ▸ div_pos hSigma (Real.sqrt_pos.2 hm0)
  have hms : (m : ℝ) * s ^ 2 = σ ^ 2 := by
    rw [← hScale42, div_pow, Real.sq_sqrt hm0.le]
    field_simp
  have hScaleBound16 : s < r / 100 := hSigmaLt2.trans_le (min_le_left _ _)
  have hsAux2 : (R + 11) * s < r / 2 := by
    have h : s < r / (2 * (R + 11)) := hSigmaLt2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have hRsPos : 0 < R * s := mul_pos hRPos26 hs0
  have hElevenSMulLt : 11 * s < r / 2 := by linarith
  obtain ⟨k, y, hk, hYAlgOfSize, hdisj, hDense2⟩ := hSigmaLe9
  have hHalf2 : 1 / (2 * R) * (R * s) = s / 2 := by field_simp
  have hClosed4 : ∀ z, dist z y₀ + s < r → closedBall z s ⊆ ball y₀ r := by
    intro z hz x hx
    rw [mem_ball]
    rw [mem_closedBall] at hx
    linarith [dist_triangle x z y₀]
  have hApproxDist : ∀ a ∈ G, ∀ z, dist z a < 10 * s → closedBall z s ⊆ ball y₀ r ∧
      leviTrace (convolve ρ s w) z ≤ Λ := by
    intro a ha z hz
    have ha0 : dist a y₀ < r / 2 := (hGAux2 a ha).1
    refine ⟨hClosed4 z (by linarith [dist_triangle z a y₀]), ?_⟩
    exact (((hGAux2 a ha).2 s ⟨hs0, hScaleBound16⟩).2 z hz).trans hLambdaLe
  have hExpLe14 : ∀ a ∈ G, ∫⁻ z in ball a (2 * s),
      ENNReal.ofReal (Real.exp ((m : ℝ) * convolve ρ s w z - (m : ℝ) * w z)) ≤
        ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂ := by
    intro a ha
    have ha0 : dist a y₀ < r / 2 := (hGAux2 a ha).1
    have hsub : ball a (8 * s) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle x a y₀]
    refine RescaledMassEstimates.lintegral_exp_sub_le_of_unit_mass hL hP hE (W := fun z => (m : ℝ) * w z)
      (S := fun z => (m : ℝ) * convolve ρ s w z) (L := m * Λ) hs0 (by positivity)
      (plurisubharmonic_const_mul_mono hPhiAdmissible hsub hm0.le) ?_ ?_ ?_
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, hDistLe38⟩ := hApproxDist a ha z hz'
      obtain ⟨hcd, -, hlv⟩ := hSpec10 s hs0 z hcz hDistLe38
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [levi_form_const_mul hL _ (hcd.of_le (by simp)) u, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlv u).2 hm0.le
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, -⟩ := hApproxDist a ha z hz'
      exact mul_le_mul_of_nonneg_left (hBallEstimate.2 s hs0 z hcz).2.1 hm0.le
    · have hg := ((hGAux2 a ha).2 s ⟨hs0, hScaleBound16⟩).1
      have h1 : (m : ℝ) * (convolve ρ s w a - w a) ≤ m * (Λ * s ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) hm0.le
      calc (m : ℝ) * convolve ρ s w a - m * w a + 64 * n * (m * Λ) * s ^ 2
          = m * (convolve ρ s w a - w a) + 64 * n * Λ * (m * s ^ 2) := by ring
        _ ≤ m * (Λ * s ^ 2) + 64 * n * Λ * (m * s ^ 2) := by linarith
        _ = Λ * (m * s ^ 2) * (1 + 64 * n) := by ring
        _ = Λ * σ ^ 2 * (1 + 64 * n) := by rw [hms]
        _ ≤ κ := hSigmaKappa
  have hTCompare : ∀ i : Fin k, ∃ g : ComplexVec n → ℂ, isTestFunctionOn (ball y₀ r) g ∧
      tsupport g ⊆ closedBall (y i) (R * s / 2) ∧
      (cardCover : ENNReal) * mass2 (ball y₀ r) (fun z => normSq2 fun j => wirtingerDbar g z (restrictToVar j)) (fun z => (m : ℝ) * w z) <
        ENNReal.ofReal (τ * m) * mass2 (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
    intro i
    have hyAux14 : dist (y i) y₀ < r / 2 := (hGAux2 _ (hYAlgOfSize i)).1
    have hV : ∀ z ∈ ball (y i) (R * s), ContDiffAt ℝ ∞ (fun x => (m : ℝ) * convolve ρ s w x) z ∧
        ∀ u, σ ^ 2 * l * normSq2 u ≤ s ^ 2 * leviForm2 (fun x => (m : ℝ) * convolve ρ s w x) z u ∧
          s ^ 2 * leviForm2 (fun x => (m : ℝ) * convolve ρ s w x) z u ≤ σ ^ 2 * Λ * normSq2 u := by
      intro z hz
      obtain ⟨a, ha, hza⟩ := hDense2 i z hz
      rw [hHalf2] at hza
      obtain ⟨hcz, hDistLe38⟩ := hApproxDist a ha z (by linarith)
      obtain ⟨hcd, -, hlv⟩ := hSpec10 s hs0 z hcz hDistLe38
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [levi_form_const_mul hL _ (hcd.of_le (by simp)) u]
      have e : s ^ 2 * ((m : ℝ) * leviForm2 (convolve ρ s w) z u) = σ ^ 2 * leviForm2 (convolve ρ s w) z u := by
        rw [← hms]; ring
      rw [e, mul_assoc, mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left (hlv u).1 (sq_nonneg σ),
        mul_le_mul_of_nonneg_left (hlv u).2 (sq_nonneg σ)⟩
    obtain ⟨H, hDiffOn6, hLowerBound38, hUpperBound30⟩ := RescaledPeakSection.rescaled_weighted_peak_section hL hC₁ hs0 (by linarith) hV
    have hcb : closedBall (y i) (R * s / 2) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_closedBall] at hx
      rw [mem_ball]
      linarith [dist_triangle x (y i) y₀]
    have hWV : ∀ z ∈ ball (y i) (R * s), (m : ℝ) * w z ≤ (m : ℝ) * convolve ρ s w z := by
      intro z hz
      have hz' : dist z (y i) < R * s := hz
      have hcz : closedBall z s ⊆ ball y₀ r := hClosed4 z (by linarith [dist_triangle z (y i) y₀])
      exact mul_le_mul_of_nonneg_left (hBallEstimate.2 s hs0 z hcz).2.1 hm0.le
    have hPointwise24 : ∀ z ∈ ball (y i) ((R - 1) * s), δ * R * s ≤ ‖z - y i‖ →
        ‖H z‖ ^ 2 * Real.exp (-((fun x => (m : ℝ) * convolve ρ s w x) z)) ≤
          max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
      intro z hz hZAux2
      have hq : δ * R ≤ ‖z - y i‖ / s := by rw [le_div_iff₀ hs0]; exact hZAux2
      have hExp : Real.exp (-(σ ^ 2 * l / 8) * (‖z - y i‖ / s) ^ 2) ≤
          Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
        apply Real.exp_le_exp.2
        have h0 : 0 ≤ σ ^ 2 * l / 8 := by positivity
        have hsq : (δ * R) ^ 2 ≤ (‖z - y i‖ / s) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
        have := mul_le_mul_of_nonneg_left hsq h0
        have e : -(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2 = -(σ ^ 2 * l / 8 * (δ * R) ^ 2) := by ring
        rw [e]
        linarith
      exact (hUpperBound30 z hz).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hExp (le_max_right _ _)))
    obtain ⟨g, hWeightAux, hDifferentiable5, hPlaceBound3, hGEstimate5⟩ := exists_cutoff_with_weighted_bounds hH hχ h1 hsupp hK (U := ball y₀ r)
      (W := fun z => (m : ℝ) * w z) (V := fun x => (m : ℝ) * convolve ρ s w x) hs0 hFourLeR hOneLeDeltaR
      (by positivity) hcb hDiffOn6 hLowerBound38 hPointwise24 hWV
    refine ⟨g, hWeightAux, hDifferentiable5, ?_⟩
    have hcover : ∫⁻ z in ball (y i) (R * s),
        ENNReal.ofReal (Real.exp ((m : ℝ) * convolve ρ s w z - (m : ℝ) * w z)) ≤
          N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂) := by
      obtain ⟨p, hp⟩ := hcov (s / 2) (by positivity) (y i)
      rw [show 2 * R * (s / 2) = R * s by ring] at hp
      refine lintegral_le_of_finite_ball_cover hp fun j hNonzero => ?_
      obtain ⟨z, hMemBall7, hz2⟩ := hNonzero
      obtain ⟨a, ha, hza⟩ := hDense2 i z hMemBall7
      rw [hHalf2] at hza
      have hsub : ball (y i) (R * s) ∩ ball (p j) (s / 2) ⊆ ball a (2 * s) := by
        intro x hx
        have h1 : dist x (p j) < s / 2 := hx.2
        have h2 : dist z (p j) < s / 2 := hz2
        rw [mem_ball]
        linarith [dist_triangle x (p j) a, dist_triangle (p j) z a, dist_comm z (p j)]
      exact (lintegral_mono_set hsub).trans (hExpLe14 a ha)
    have hMulAux11 : (cardCover : ℝ) * (n * hDeltaBound10 ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
        N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2 := by
      calc (cardCover : ℝ) * (n * hDeltaBound10 ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
            N * 4 ^ n * C₂
          = cardCover * (n * hDeltaBound10 ^ 2 * max C₁ 0) * 4 ^ n * C₂ * N *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by ring
        _ ≤ cardCover * (n * hDeltaBound10 ^ 2 * max C₁ 0) * 4 ^ n * C₂ * (2 * (2 * R) + 3) ^ (2 * n) *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by gcongr
        _ < τ * R ^ 2 * σ ^ 2 := hMainBound11
    calc (cardCover : ENNReal) * mass2 (ball y₀ r) (fun z => normSq2 fun j => wirtingerDbar g z (restrictToVar j))
          (fun z => (m : ℝ) * w z)
        ≤ (cardCover : ENNReal) * (ENNReal.ofReal (n * hDeltaBound10 ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2) *
            (N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂))) := by
          gcongr
          exact hPlaceBound3.trans (by gcongr)
      _ = ENNReal.ofReal ((cardCover : ℝ) * (n * hDeltaBound10 ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2 *
            (N * ((2 * s) ^ (2 * n) * C₂)))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp
      _ < ENNReal.ofReal (τ * m * s ^ (2 * n)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (rescaled_cutoff_energy_lt2 hs0 hRPos26 hms hMulAux11)
      _ = ENNReal.ofReal (τ * m) * ENNReal.ofReal (s ^ (2 * n)) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (τ * m) * mass2 (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
          gcongr
  choose g hg using hTCompare
  have hw0 : (m : ℝ) • (w + τ • (0 : ComplexVec n → ℝ)) = fun z => (m : ℝ) * w z := by
    funext z; simp
  refine ⟨k, g, ?_, fun i => ⟨(hg i).1, y i, ?_, fun z hz => ?_⟩, fun i j hij => ?_, fun i => ?_⟩
  · have hpos : 0 < (R * s) ^ (2 * n) := by positivity
    have hRSigmaPos : (R * s) ^ (2 * n) * (m : ℝ) ^ n = (R * σ) ^ (2 * n) := by
      rw [pow_mul, pow_mul, ← mul_pow, mul_pow R s 2, mul_pow R σ 2, ← hms]; ring
    have h2 : (cardCover : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) ≤ k * (R * s) ^ (2 * n) := by
      calc (cardCover : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) = cardCover * τ * (R * σ) ^ (2 * n) := by
            rw [← hRSigmaPos]; ring
        _ ≤ (cardCover + 1) * τ * (R * σ) ^ (2 * n) := by gcongr; linarith
        _ ≤ c' := hTauAux
        _ ≤ k * (R * s) ^ (2 * n) := hk
    exact le_of_mul_le_mul_right h2 hpos
  · exact ball_subset_ball (half_le_self hr.le) (hGAux2 _ (hYAlgOfSize i)).1
  · have hz' : ‖z - y i‖ ≤ R * s / 2 := by rw [← dist_eq_norm]; exact (hg i).2.1 hz
    calc τ * m * ‖z - y i‖ ^ 2 ≤ τ * m * (R * s / 2) ^ 2 := by gcongr
      _ = τ * (R * σ) ^ 2 / 4 := by rw [mul_pow R σ, ← hms]; ring
      _ ≤ 1 := by rw [div_le_one (by norm_num)]; exact hTauQuarter
  · have hsub : ∀ j, tsupport (g j) ⊆ ball (y j) (R * s) := fun j =>
      (hg j).2.1.trans (closedBall_subset_ball (by linarith))
    exact (hdisj hij).mono (hsub i) (hsub j)
  · rw [hw0]
    exact (hg i).2.2

end ArithmeticCore.Hyperbolic2
