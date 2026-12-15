/- Reading edition
Combines disc integral formulas, initial conditions and idempotence inputs with a
perturbation of the mollifier to carry out one step perturbing holomorphic disc frames.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.C.CircleMeanBoundFromLeviForm
import P.Hyperbolicity.A.AnalyticFramesForDiscVariations
import P.Hyperbolicity.U.UniformTripleFormVariation
import P.Hyperbolicity.I.InterchangeOfCircleAverages
import P.Hyperbolicity.C.CircleIntegrabilityOfParameterAverages

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.WeightedDiscVariationBoundStep

namespace ArithmeticCore.Hyperbolic2


theorem disc_frame_perturbation_step : WeightedDiscVariationBoundStep := by
  intro hG hGEstimate hCMul hFAux hCBound N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, hRho1Pos, hRho1Le, hfr⟩ := AnalyticFramesForDiscVariations.exists_analytic_frame_for_variation hCMul hCBound C.toCone ρ T hρ
  obtain ⟨s₀, hs₀, hS0Prop⟩ := UniformTripleFormVariation.uniform_tripleForm_variation_bound hFAux C δ φ ρ T hφ hρ η hη
  have hFLast := (hFAux N n C δ φ hφ).2.2.2
  have hFThird := (hFAux N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min hRho1Pos hs₀)] with s hs
  intro X B L V Y hX hV hY
  obtain ⟨F, hF⟩ := hfr X B L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have hsLtRho1 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have hsLtS0 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  obtain ⟨W, R, -, hYProp⟩ := hY.2
  have hYBound : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (ball_subset_ball hRho1Le ht) z hz).1
  have hYCenter : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (hYProp t (ball_subset_ball hRho1Le ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self hRho1Pos
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (hYProp 0 (ball_subset_ball hRho1Le h0)).2.1 z hz
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => weightedLogGramPotential δ φ (Y t z) (F t z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.weightedGreenEnergy δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - weightedLogGramPotential δ φ (X 0) (F 0 0) := by
    intro t ht
    subst hP
    rw [hFLast (Y t) (F t) (fun z hz => (hYBound t ht z hz).comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).2), hYCenter t ht, (hF t ht).2]
  have hValueEq : C.weightedGreenEnergy δ φ X = Real.circleAverage (P 0) 0 1 - weightedLogGramPotential δ φ (X 0) (F 0 0) := by
    subst hP
    rw [hFLast X (F 0) hX.2.1.1 (fun z hz => ((hF 0 h0).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => by rw [← hYX z hz]; exact ((hF 0 h0).1 z hz).2)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have hProdMem : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball hsLtRho1 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact UniformTripleFormVariation.continuousOn_pair_frame_quantity hGEstimate C.toCone δ φ hφ _ Y F
      (fun p hp => (hYBound p.1 (hProdMem p hp).1 p.2 (hProdMem p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (hProdMem p hp).1).1 p.2 (hProdMem p hp).2).1.continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (hProdMem p hp).1).1 p.2 (hProdMem p hp).2).2)
  have habs : |s| = s := abs_of_pos hs0
  have hPCont : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := InterchangeOfCircleAverages.circleIntegrable_and_average_comm P s hPCont
  have hAvgCont := CircleIntegrabilityOfParameterAverages.circleIntegrable_first_circleAverage P s hPCont
  have hP0Cont : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have hEstimate := UniformTripleFormVariation.continuousOn_tripleForm_sphere hFAux C δ φ T hφ X B L V hX hV
  have hK : EqOn (fun t => C.weightedGreenEnergy δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - weightedLogGramPotential δ φ (X 0) (F 0 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball hsLtRho1 ht)
  have hIntegrable : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - weightedLogGramPotential δ φ (X 0) (F 0 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 hIntegrable, ?_⟩
  have hAvgLe : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have hzClosed : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have hScaleAnalytic : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have hYAnalytic2 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) (hYBound _ (hmem u hu) z hzClosed) (hScaleAnalytic u)
    have hFAnalytic : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => F ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => F p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) ((hF _ (hmem u hu)).1 z hzClosed).1 (hScaleAnalytic u)
    have hEventuallyOnBall : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u,
        C.IsFrame2 (Y ((s : ℂ) * v) z) (F ((s : ℂ) * v) z) := fun u hu =>
      Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v hvMem => ((hF _ hvMem).1 z hzClosed).2
    have hSubharmonic := CircleMeanBoundFromLeviForm.circleAverage_sub_center_le_of_levi hG (fun u => weightedLogGramPotential δ φ (Y ((s : ℂ) * u) z) (F ((s : ℂ) * u) z)) (s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η))
      (fun u hu => (hFThird _ _ u (hYAnalytic2 u hu) (hFAnalytic u hu) (hEventuallyOnBall u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(hFThird _ _ u (hYAnalytic2 u hu') (hFAnalytic u hu') (hEventuallyOnBall u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, UniformTripleFormVariation.triple_form_real_smul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply hS0Prop X B L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at hSubharmonic ⊢
    linarith
  have hSumIntegrable : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η)) 0 1 :=
    (hP0Cont.add (continuousOn_const.mul (hEstimate.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono hAvgCont hSumIntegrable hAvgLe
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.tripleForm δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := hP0Cont.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.tripleForm δ φ (X z) (V z)) 0 1 := hEstimate.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (hEstimate.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.tripleForm δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.tripleForm δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, hValueEq]
  linarith

end ArithmeticCore.Hyperbolic2
