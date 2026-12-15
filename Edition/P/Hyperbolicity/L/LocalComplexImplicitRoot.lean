/- Reading edition
Constructs a local solution through a zero of a complex C¹ function with nonzero scalar
partial derivative, proving differentiability at the base point.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Filter Topology

namespace ArithmeticCore.Hyperbolic2.baseData21.BaseComparisonStep.LocalComplexImplicitRoot

theorem exists_local_implicit_root2 {n : ℕ} {f : ComplexVec n × ℂ → ℂ} {x : ComplexVec n} {t c : ℂ}
    (hf : ContDiffAt ℂ 1 f (x, t)) (hc : HasDerivAt (fun s => f (x, s)) c t) (hc0 : c ≠ 0)
    (h0 : f (x, t) = 0) :
    ∃ φ : ComplexVec n → ℂ, φ x = t ∧ DifferentiableAt ℂ φ x ∧ ∀ᶠ ξ in 𝓝 x, f (ξ, φ ξ) = 0 := by
  set D := fderiv ℂ f (x, t) with hDDef
  have hD : HasStrictFDerivAt f D (x, t) := hf.hasStrictFDerivAt one_ne_zero
  have hDAux2 : D ((0 : ComplexVec n), (1 : ℂ)) = c := by
    have h1 : HasDerivAt (fun s : ℂ => ((x, s) : ComplexVec n × ℂ)) ((0 : ComplexVec n), (1 : ℂ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (hD.hasFDerivAt.comp_hasDerivAt t h1).unique hc
  have hsplit : ∀ (u : ComplexVec n) (s : ℂ), D (u, s) = D (u, 0) + s * c := by
    intro u s
    have : ((u, s) : ComplexVec n × ℂ) = (u, 0) + s • ((0 : ComplexVec n), (1 : ℂ)) := by ext <;> simp
    rw [this, map_add, map_smul, hDAux2, smul_eq_mul]
  set Φ' : (ComplexVec n × ℂ) →L[ℂ] (ComplexVec n × ℂ) := (ContinuousLinearMap.fst ℂ (ComplexVec n) ℂ).prod D
    with hPhiAux
  set Ψ : (ComplexVec n × ℂ) →L[ℂ] (ComplexVec n × ℂ) := (ContinuousLinearMap.fst ℂ (ComplexVec n) ℂ).prod
      (c⁻¹ • (ContinuousLinearMap.snd ℂ (ComplexVec n) ℂ -
        (D.comp (ContinuousLinearMap.inl ℂ (ComplexVec n) ℂ)).comp (ContinuousLinearMap.fst ℂ (ComplexVec n) ℂ)))
    with hΨ
  have hleft : Function.LeftInverse Ψ Φ' := by
    rintro ⟨u, s⟩
    simp only [hPhiAux, hΨ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit u s]
    ext
    · rfl
    · simp only
      field_simp
      ring
  have hright : Function.RightInverse Ψ Φ' := by
    rintro ⟨u, r⟩
    simp only [hPhiAux, hΨ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit]
    ext
    · rfl
    · simp only
      field_simp
      ring
  set e := ContinuousLinearEquiv.equivOfInverse Φ' Ψ hleft hright
  have hΦ : HasStrictFDerivAt (fun p : ComplexVec n × ℂ => (p.1, f p))
      (e : (ComplexVec n × ℂ) →L[ℂ] (ComplexVec n × ℂ)) (x, t) :=
    hasStrictFDerivAt_fst.prodMk hD
  have himage : (((x, t) : ComplexVec n × ℂ).1, f (x, t)) = (x, 0) := by simp [h0]
  refine ⟨fun ξ => (hΦ.localInverse _ _ _ (ξ, 0)).2, ?_, ?_, ?_⟩
  · have h := hΦ.localInverse_apply_image
    rw [himage] at h
    simp only
    rw [h]
  · have hψ : DifferentiableAt ℂ (hΦ.localInverse _ _ _) (x, 0) := by
      have h := hΦ.to_localInverse.differentiableAt
      rwa [himage] at h
    have hBounds2 : DifferentiableAt ℂ (fun ξ : ComplexVec n => ((ξ, 0) : ComplexVec n × ℂ)) x :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (hψ.comp x hBounds2).snd
  · have hRealization := hΦ.eventually_right_inverse
    rw [himage] at hRealization
    have htend : Tendsto (fun ξ : ComplexVec n => ((ξ, 0) : ComplexVec n × ℂ)) (𝓝 x) (𝓝 (x, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [htend.eventually hRealization] with ξ hξ
    have h1 := congrArg Prod.fst hξ
    have h2 := congrArg Prod.snd hξ
    simp only at h1 h2
    have hNondeg : hΦ.localInverse _ _ _ (ξ, 0) = (ξ, (hΦ.localInverse _ _ _ (ξ, 0)).2) :=
      Prod.ext h1 rfl
    rw [← hNondeg]
    exact h2

end ArithmeticCore.Hyperbolic2.baseData21.BaseComparisonStep.LocalComplexImplicitRoot
