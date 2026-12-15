/- Reading edition
Constructs a chart analytic at the origin whose initial frame is prescribed and whose
chart frames remain valid on the cone near the origin.
-/

import P.Hyperbolicity.C.ConeDiscVariationConditions
import P.Hyperbolicity.P.PolynomialGradientAndEulerIdentity
import P.Hyperbolicity.C.ConeTangentEquationsAndRank

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2.AnalyticConeCharts

variable {N n : ℕ}

theorem exists_analytic_chart_with_frame (C : Cone N n) {y : ComplexVec N} (V : Fin n → ComplexVec N)
    (hV : C.IsFrame2 y (Fin.cons y V)) : ∃ χ : ComplexVec n → ComplexVec N, AnalyticAt ℂ χ 0 ∧
      chartFrame2 χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.IsFrame2 (χ t) (chartFrame2 χ t) := by
  classical
  obtain ⟨hy, hV6, hIntegrand⟩ := hV
  obtain ⟨μ, hμ, hloc⟩ := ConeTangentRank.exists_local_indep_equations C hy
  let g : Fin C.codim → ComplexVec N := fun a => evalGradient (C.eqn (μ a)) y
  let F : ComplexVec N → ComplexVec C.codim := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  choose L hL hLocalBound using fun a => PolynomialGradientEuler.hasStrictFDerivAt_eval (C.eqn (μ a)) y
  have hF : HasStrictFDerivAt F (ContinuousLinearMap.pi L) y := hasStrictFDerivAt_pi.2 hL
  obtain ⟨U₀, hU₀⟩ := (Matrix.of g).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (ConeTangentRank.surjective_mulVecLin_of_indep_rows g hμ))
  let U : ComplexVec C.codim →L[ℂ] ComplexVec N := LinearMap.toContinuousLinearMap U₀
  have hLU : ∀ w, ContinuousLinearMap.pi L (U w) = w := by
    intro w
    funext a
    have h := congr_fun (LinearMap.congr_fun hU₀ w) a
    simpa [hLocalBound, Matrix.mulVec, U, g] using h
  let A : ComplexVec n →L[ℂ] ComplexVec N := ∑ j, (ContinuousLinearMap.proj j).smulRight (V j)
  have hA : ∀ t, A t = ∑ j, t j • V j := fun t => by simp [A]
  have hAAux6 : ∀ t, ContinuousLinearMap.pi L (A t) = 0 := by
    intro t
    funext a
    have hT : ∀ j, evalGradient (C.eqn (μ a)) y ⬝ᵥ V j = 0 := fun j => by
      simpa using hV6 j.succ (μ a)
    simp [hA, map_sum, map_smul, hLocalBound, hT]
  let Φ' : ComplexVec n × ComplexVec C.codim →L[ℂ] ComplexVec N :=
    A.comp (ContinuousLinearMap.fst ℂ _ _) + U.comp (ContinuousLinearMap.snd ℂ _ _)
  let Φ : ComplexVec n × ComplexVec C.codim → ComplexVec N := fun p => y + Φ' p
  have hΦ : ∀ p, HasStrictFDerivAt Φ Φ' p := fun p => Φ'.hasStrictFDerivAt.const_add y
  have hPhi : Φ 0 = y := by simp [Φ]
  let Λ : ComplexVec n × ComplexVec C.codim → ComplexVec n × ComplexVec C.codim := fun p => (p.1, F (Φ p))
  have hF0 : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (Φ 0) := by rw [hPhi]; exact hF
  have hDeriv5 : HasStrictFDerivAt Λ ((ContinuousLinearMap.fst ℂ _ _).prod ((ContinuousLinearMap.pi L).comp Φ')) 0 :=
    hasStrictFDerivAt_fst.prodMk (hF0.comp 0 (hΦ 0))
  let e := ContinuousLinearEquiv.refl ℂ (ComplexVec n × ComplexVec C.codim)
  have auxiliaryBlockCompatibility : (ContinuousLinearMap.fst ℂ (ComplexVec n) (ComplexVec C.codim)).prod ((ContinuousLinearMap.pi L).comp Φ') =
      (e : (ComplexVec n × ComplexVec C.codim) →L[ℂ] (ComplexVec n × ComplexVec C.codim)) := by
    refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
    simp [Φ', hAAux6, hLU, e]
  have hΛ : HasStrictFDerivAt Λ (e : (ComplexVec n × ComplexVec C.codim) →L[ℂ] (ComplexVec n × ComplexVec C.codim)) 0 := auxiliaryBlockCompatibility ▸ hDeriv5
  have hAevalY : F y = 0 := funext fun a => hy.2 (μ a)
  have hLambdaNonneg : Λ 0 = 0 := by simp [Λ, hPhi, hAevalY]
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hs : (0 : ComplexVec n × ComplexVec C.codim) ∈ P.source := hΛ.mem_toOpenPartialHomeomorph_source
  have ht : (0 : ComplexVec n × ComplexVec C.codim) ∈ P.target := by
    simpa [hLambdaNonneg] using hΛ.image_mem_toOpenPartialHomeomorph_target
  have hP0 : P.symm 0 = 0 := by
    have := P.left_inv hs
    simpa [P, hLambdaNonneg] using this
  have hLambdaAux2 : AnalyticAt ℂ Λ 0 := by
    refine analyticAt_fst.prod ?_
    have hFa : AnalyticAt ℂ F (Φ 0) := AnalyticAt.pi fun a => PolynomialGradientEuler.analytic_at_mv_polynomial_eval7 _ _
    exact hFa.comp (analyticAt_const.add (Φ'.analyticAt _))
  have hsymm : AnalyticAt ℂ P.symm 0 := by
    refine P.analyticAt_symm (i := e) ht ?_ ?_
    · simpa [hP0, P] using hLambdaAux2
    · simpa [hP0, P] using hΛ.hasFDerivAt.fderiv
  let χ : ComplexVec n → ComplexVec N := fun t => Φ (P.symm (t, 0))
  have hZeroAux : ((0 : ComplexVec n), (0 : ComplexVec C.codim)) = 0 := rfl
  have hBounds2 : Tendsto (fun t : ComplexVec n => (t, (0 : ComplexVec C.codim))) (𝓝 0) (𝓝 0) := by
    rw [← hZeroAux]
    exact (continuous_id.prodMk (continuous_const (y := (0 : ComplexVec C.codim)))).tendsto (0 : ComplexVec n)
  have hMapAux8 : AnalyticAt ℂ (fun t : ComplexVec n => (t, (0 : ComplexVec C.codim))) 0 := analyticAt_id.prod analyticAt_const
  have hψ : AnalyticAt ℂ (fun t : ComplexVec n => P.symm (t, 0)) 0 :=
    AnalyticAt.comp (g := P.symm) (f := fun t : ComplexVec n => (t, (0 : ComplexVec C.codim))) (x := 0) hsymm hMapAux8
  have hChiAnalytic : AnalyticAt ℂ χ 0 := (analyticAt_const.add (Φ'.analyticAt _)).comp hψ
  have hChiNeZero : χ 0 = y := by
    show Φ (P.symm ((0 : ComplexVec n), (0 : ComplexVec C.codim))) = y
    rw [Prod.mk_zero_zero, hP0, hPhi]
  have hinv : HasStrictFDerivAt P.symm (e.symm : (ComplexVec n × ComplexVec C.codim) →L[ℂ] (ComplexVec n × ComplexVec C.codim)) 0 := by
    have := hΛ.to_localInverse
    rw [hLambdaNonneg] at this
    exact this
  have hPsiLocal : HasFDerivAt (fun t : ComplexVec n => P.symm (t, 0))
      ((e.symm : (ComplexVec n × ComplexVec C.codim) →L[ℂ] (ComplexVec n × ComplexVec C.codim)).comp
        (ContinuousLinearMap.inl ℂ (ComplexVec n) (ComplexVec C.codim))) 0 :=
    have h1 : HasFDerivAt P.symm (e.symm : (ComplexVec n × ComplexVec C.codim) →L[ℂ] (ComplexVec n × ComplexVec C.codim))
        ((ContinuousLinearMap.inl ℂ (ComplexVec n) (ComplexVec C.codim)) 0) := hinv.hasFDerivAt
    h1.comp (0 : ComplexVec n) (ContinuousLinearMap.inl ℂ (ComplexVec n) (ComplexVec C.codim)).hasFDerivAt
  have hD : HasFDerivAt χ (Φ'.comp ((e.symm : (ComplexVec n × ComplexVec C.codim) →L[ℂ] (ComplexVec n × ComplexVec C.codim)).comp
      (ContinuousLinearMap.inl ℂ (ComplexVec n) (ComplexVec C.codim)))) 0 :=
    (hΦ _).hasFDerivAt.comp (0 : ComplexVec n) hPsiLocal
  have hInitial : chartFrame2 χ 0 = Fin.cons y V := by
    unfold chartFrame2
    rw [hChiNeZero, hD.fderiv]
    congr 1
    funext j
    simp [Φ', e, hA, restrictToVar, Pi.single_apply, ite_smul]
  have hT : ∀ᶠ t in 𝓝 (0 : ComplexVec n), ((t, (0 : ComplexVec C.codim)) ∈ P.target) :=
    hBounds2.eventually (P.open_target.mem_nhds ht)
  have hFAux4 : ∀ᶠ t in 𝓝 (0 : ComplexVec n), F (χ t) = 0 := hT.mono fun t hTMul => by
    have := P.right_inv hTMul
    exact congrArg Prod.snd this
  have hCharpolyRoot : Tendsto χ (𝓝 0) (𝓝 y) := hChiNeZero ▸ hChiAnalytic.continuousAt.tendsto
  have hPeriod : ∀ᶠ t in 𝓝 (0 : ComplexVec n), χ t ∈ C.periodPoints2 :=
    ((hCharpolyRoot.eventually hloc).and hFAux4).mono fun t h => h.1 fun a => congrFun h.2 a
  have hcont : ContinuousAt (fun t => chartFrame2 χ t) 0 := by
    refine continuousAt_pi.2 fun a => ?_
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [chartFrame2] using hChiAnalytic.continuousAt
    · simpa [chartFrame2] using hChiAnalytic.fderiv.continuousAt.clm_apply continuousAt_const
  have hIndepAux2 : ∀ᶠ t in 𝓝 (0 : ComplexVec n), LinearIndependent ℂ (chartFrame2 χ t) := by
    have h1 := hcont.tendsto
    rw [hInitial] at h1
    exact h1.eventually hIntegrand.eventually
  refine ⟨χ, hChiAnalytic, hInitial, ?_⟩
  filter_upwards [hPeriod.eventually_nhds, hChiAnalytic.eventually_analyticAt, hIndepAux2] with t ht hAnalytic55 hli
  refine ⟨ht.self_of_nhds, fun a => ?_, hli⟩
  refine Fin.cases ?_ (fun i => ?_) a
  · intro j
    obtain ⟨d, hd⟩ := C.homogeneous j
    simp only [chartFrame2, Fin.cons_zero]
    rw [PolynomialGradientEuler.gradient_dot_self_eq_degree_mul_eval hd, (ht.self_of_nhds).2 j, mul_zero]
  · intro j
    obtain ⟨dimBound2, hIterAux4, hEqnSpec2⟩ := PolynomialGradientEuler.hasStrictFDerivAt_eval (C.eqn j) (χ t)
    have h1 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (dimBound2.comp (fderiv ℂ χ t)) t :=
      hIterAux4.hasFDerivAt.comp t hAnalytic55.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (0 : ComplexVec n →L[ℂ] ℂ) t :=
      (hasFDerivAt_const (0 : ℂ) t).congr_of_eventuallyEq (ht.mono fun s hs => hs.2 j)
    have h3 := congrArg (fun D : ComplexVec n →L[ℂ] ℂ => D (restrictToVar i)) (h1.unique h2)
    simp only [chartFrame2, Fin.cons_succ]
    rw [← hEqnSpec2]
    simpa using h3

end ArithmeticCore.Hyperbolic2.AnalyticConeCharts
