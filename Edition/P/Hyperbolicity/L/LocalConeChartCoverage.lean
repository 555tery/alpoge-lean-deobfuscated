/- Reading edition
Uses the strict derivative of polynomial evaluation and surjectivity of independent row
maps to show that scalar multiples of nearby chart values cover nearby cone points.
-/

import P.Hyperbolicity.C.ConeDiscVariationConditions
import P.Hyperbolicity.P.PolynomialGradientAndEulerIdentity

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2.FiniteModelReduction

variable {N n : ℕ}

private lemma surjective_mulVecLin_of_indep {k : ℕ} (g : Fin k → ComplexVec N)
    (hg : LinearIndependent ℂ g) : Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h := Matrix.rank_eq_finrank_span_row (Matrix.of g)
  unfold Matrix.rank at h
  rw [h, Module.finrank_fin_fun]
  exact (finrank_span_eq_card hg).trans (Fintype.card_fin k)

private lemma hasStrictFDerivAt_polynomial_system {k : ℕ} (P : Fin k → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    HasStrictFDerivAt (fun z : ComplexVec N => fun a => MvPolynomial.eval z (P a))
      (LinearMap.toContinuousLinearMap (Matrix.of fun a => evalGradient (P a) y).mulVecLin) y := by
  rw [hasStrictFDerivAt_pi']
  intro a
  obtain ⟨L, hL, hvProp⟩ := PolynomialGradientEuler.hasStrictFDerivAt_eval (P a) y
  convert hL using 1
  ext v
  simp [hvProp, Matrix.mulVec]

private lemma tangent_fderiv_of_frame (C : Cone N n) (χ : ComplexVec n → ComplexVec N) (t₀ : ComplexVec n)
    (hfr : C.IsFrame2 (χ t₀) (chartFrame2 χ t₀)) (dt : ComplexVec n) : C.IsTangent2 (χ t₀) (fderiv ℂ χ t₀ dt) := by
  intro j
  have hdt : dt = ∑ i, dt i • restrictToVar i := by
    ext l
    simp [restrictToVar, Pi.single_apply]
  rw [hdt, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hfr.2.1 i.succ j
  simp only [chartFrame2, Fin.cons_succ] at this
  rw [map_smul, dotProduct_smul, this, smul_zero]

theorem eventually_exists_smul_chart (C : Cone N n) (χ : ComplexVec n → ComplexVec N) (t₀ : ComplexVec n) (hχ : AnalyticAt ℂ χ t₀)
    (hF : ∀ᶠ t in 𝓝 t₀, C.IsFrame2 (χ t) (chartFrame2 χ t)) :
    ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.periodPoints2] χ t₀, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t := by
  intro W hW
  have hfr : C.IsFrame2 (χ t₀) (chartFrame2 χ t₀) := hF.self_of_nhds
  have hy : χ t₀ ∈ C.periodPoints2 := hfr.1
  obtain ⟨μ, hμ, -⟩ := C.smooth (χ t₀) hy.1 hy.2
  let G : Matrix (Fin C.codim) (Fin N) ℂ := Matrix.of fun a => evalGradient (C.eqn (μ a)) (χ t₀)
  let F : ComplexVec N → ComplexVec C.codim := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  have hDiff : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (χ t₀) :=
    hasStrictFDerivAt_polynomial_system _ _
  obtain ⟨U, hU⟩ := G.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (surjective_mulVecLin_of_indep _ hμ))
  have hGU : ∀ w, G.mulVec (U w) = w := fun w => LinearMap.congr_fun hU w
  have hKernel2 : ∀ v, C.IsTangent2 (χ t₀) v → G.mulVec v = 0 := fun v hWitness => funext fun a => hWitness (μ a)
  have hDenom2 : C.IsTangent2 (χ t₀) (χ t₀) := by simpa [chartFrame2] using hfr.2.1 0
  have hdt : ∀ dt : ComplexVec n, fderiv ℂ χ t₀ dt = ∑ i, dt i • fderiv ℂ χ t₀ (restrictToVar i) := by
    intro dt
    conv_lhs => rw [show dt = ∑ i, dt i • restrictToVar i by ext l; simp [restrictToVar, Pi.single_apply]]
    simp [map_sum, map_smul]
  let E := ℂ × ComplexVec n × ComplexVec C.codim
  let projFst : E →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ComplexVec n × ComplexVec C.codim)
  let auxMap2 : E →L[ℂ] ComplexVec n :=
    (ContinuousLinearMap.fst ℂ (ComplexVec n) (ComplexVec C.codim)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let projSnd : E →L[ℂ] ComplexVec C.codim :=
    (ContinuousLinearMap.snd ℂ (ComplexVec n) (ComplexVec C.codim)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let U' : ComplexVec C.codim →L[ℂ] ComplexVec N := LinearMap.toContinuousLinearMap U
  let Θ : E → ComplexVec N := fun p => p.1 • χ p.2.1 + U' p.2.2
  let p₀ : E := (1, t₀, 0)
  let thetaAux : E →L[ℂ] ComplexVec N := (fderiv ℂ χ t₀).comp auxMap2 + projFst.smulRight (χ t₀) + U'.comp projSnd
  have hΘ : HasStrictFDerivAt Θ thetaAux p₀ := by
    have h2 : HasStrictFDerivAt (fun p : E => χ p.2.1) ((fderiv ℂ χ t₀).comp auxMap2) p₀ :=
      hχ.hasStrictFDerivAt.comp p₀ auxMap2.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt Θ
        (projFst p₀ • (fderiv ℂ χ t₀).comp auxMap2 + projFst.smulRight (χ p₀.2.1) + U'.comp projSnd) p₀ :=
      (projFst.hasStrictFDerivAt.fun_smul h2).add (U'.comp projSnd).hasStrictFDerivAt
    refine h3.congr_fderiv ?_
    rw [show projFst p₀ = 1 from rfl, one_smul]
  have hTheta3_2 : ∀ scalarCoord dt targetVec, thetaAux (scalarCoord, dt, targetVec) = fderiv ℂ χ t₀ dt + scalarCoord • χ t₀ + U targetVec := by
    intro scalarCoord dt targetVec
    simp only [thetaAux, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have hMulVecEq2 : ∀ scalarCoord dt targetVec, G.mulVec (thetaAux (scalarCoord, dt, targetVec)) = targetVec := by
    intro scalarCoord dt targetVec
    rw [hTheta3_2, Matrix.mulVec_add, Matrix.mulVec_add, hKernel2 _ (tangent_fderiv_of_frame C χ t₀ hfr dt),
      Matrix.mulVec_smul, hKernel2 _ hDenom2, hGU]
    simp
  have hinj : Function.Injective thetaAux := by
    refine (injective_iff_map_eq_zero thetaAux).2 ?_
    rintro ⟨scalarCoord, dt, targetVec⟩ h
    have hw : targetVec = 0 := by rw [← hMulVecEq2 scalarCoord dt targetVec, h, Matrix.mulVec_zero]
    subst hw
    rw [hTheta3_2, map_zero, add_zero, hdt] at h
    have hsum : ∑ i, (Fin.cons scalarCoord dt : Fin (n + 1) → ℂ) i • chartFrame2 χ t₀ i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [chartFrame2, add_comm] using h
    have hz := Fintype.linearIndependent_iff.1 hfr.2.2 _ hsum
    have hc : scalarCoord = 0 := by simpa using hz 0
    have ht : dt = 0 := funext fun i => by simpa using hz i.succ
    subst hc
    subst ht
    rfl
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (ComplexVec N) := by
    have := C.dim
    simp only [E, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  let e : E ≃L[ℂ] ComplexVec N :=
    (LinearMap.linearEquivOfInjective (thetaAux : E →ₗ[ℂ] ComplexVec N) hinj hdim).toContinuousLinearEquiv
  have hThetaAux3 : HasStrictFDerivAt Θ (e : E →L[ℂ] ComplexVec N) p₀ := hΘ.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hThetaEq6 : Θ p₀ = χ t₀ := by simp [Θ, p₀]
  have hMapEq12 : map Θ (𝓝 p₀) = 𝓝 (χ t₀) := hThetaEq6 ▸ hThetaAux3.map_nhds_eq_of_equiv
  let Λ : E → E := fun p => (p.1, p.2.1, F (Θ p))
  have hΛ : HasStrictFDerivAt Λ ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) p₀ := by
    have hFDeriv3 : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (Θ p₀) := by
      rw [hThetaEq6]; exact hDiff
    have h := projFst.hasStrictFDerivAt.prodMk (auxMap2.hasStrictFDerivAt.prodMk (hFDeriv3.comp p₀ hΘ))
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨scalarCoord, dt, targetVec⟩ => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hMulVecEq2]
    rfl
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hsrc : P.source ∈ 𝓝 p₀ := P.open_source.mem_nhds hΛ.mem_toOpenPartialHomeomorph_source
  have htend : Tendsto (fun p : E => p.2.1) (𝓝 p₀) (𝓝 t₀) := auxMap2.continuous.tendsto p₀
  have hGood : ∀ᶠ p in 𝓝 p₀, p ∈ P.source ∧ p.2.1 ∈ W ∧ χ p.2.1 ∈ C.periodPoints2 :=
    (Filter.eventually_of_mem hsrc fun _ h => h).and
      (htend.eventually ((Filter.eventually_of_mem hW fun _ h => h).and (hF.mono fun _ h => h.1)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hGood
  have hCompat : Θ '' ball p₀ ε ∈ 𝓝 (χ t₀) := hMapEq12 ▸ image_mem_map (ball_mem_nhds p₀ hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hCompat] with z hz hzC
  obtain ⟨⟨c, t, w⟩, hp, rfl⟩ := hz
  have hp' : ((c, t, 0) : E) ∈ ball p₀ ε := by
    rw [mem_ball] at hp ⊢
    refine lt_of_le_of_lt ?_ hp
    simp only [Prod.dist_eq, dist_self, p₀]
    exact max_le_max le_rfl (max_le_max le_rfl dist_nonneg)
  obtain ⟨hs, htMemW, hTraceEq6⟩ := hball hp
  obtain ⟨hs', -, -⟩ := hball hp'
  have hLambdaEq3 : Λ (c, t, w) = Λ (c, t, 0) := by
    have h1 : F (Θ (c, t, w)) = 0 := funext fun a => hzC.2 (μ a)
    have h2 : F (Θ (c, t, 0)) = 0 := by
      funext a
      obtain ⟨d, hd⟩ := C.homogeneous (μ a)
      simp only [F, Θ, map_zero, add_zero]
      rw [PolynomialGradientEuler.eval_smul_of_is_homogeneous17 hd, hTraceEq6.2 (μ a), mul_zero]
      rfl
    simp only [Λ, h1, h2]
  have heq := P.injOn hs hs' hLambdaEq3
  have hw : w = 0 := congrArg (fun p : E => p.2.2) heq
  subst hw
  exact ⟨t, htMemW, c, by simp [Θ]⟩

end ArithmeticCore.Hyperbolic2.FiniteModelReduction
