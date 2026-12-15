/- Reading edition
Combines a large-prime congruence hypothesis and a nonzero relation between compatible
period lattices to derive the stated relation between two curves under an additional
exclusion.
-/

module
public import P.Consequences.I.IsogenyMultipliersAndTorsionMatricesPart3
public import P.Consequences.C.CompatibleComplexTorsionBasesPart3
public import P.Consequences.F.FixedAlgebraicElementsOfNumberFieldsPart3
public import P.Consequences.A.AlgebraicityOfPeriodMultipliersPart3
public import P.Consequences.L.LatticeScalarWeierstrassHomomorphismPart3
public import P.Consequences.M.ModularPolynomialAndOrbitHeightStatementsPart3
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.I.ImaginaryQuadraticLatticeMultipliersPart3
public import P.Consequences.M.MultiplierCommonDenominatorPart3
public import P.Consequences.M.MultiplierAutomorphismRootOfUnityPart3
public import P.Consequences.C.CMEndomorphismMatrixNotScalarPart3
public import P.Consequences.G.GaloisFixesIsogenyMultipliersPart3
public import P.Consequences.G.GaloisTorsionScalarActionPart3
public import P.Consequences.F.FixedMultiplierFromQuadraticActionPart3
public import P.Consequences.I.IntegralJInvariantCriterionPart3
public import P.Consequences.F.FieldExtensionDegreeForAlgebraicValuesPart3
public import P.Consequences.S.ScalarTorsionActionDescentPart3
public import P.Consequences.S.ScalarTorsionPrimeBoundPart3

@[expose] public section

namespace ArithmeticResults

open Module

private theorem map_curve_eq_of_comp_embedding_eq {F : Type} [Field F] (W : WeierstrassCurve F) {σ : F →+* ℂ}
    {τ : ℂ ≃+* ℂ} (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
  rw [WeierstrassCurve.map_map, hτ]

private theorem symm_comp_embedding_eq {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have hx : τ (σ x) = σ x := RingHom.congr_fun hτ x
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  rw [← hx, RingEquiv.symm_apply_apply, hx]

private theorem j_inv_map {K K' : Type} [Field K] [Field K'] (W : WeierstrassCurve K)
    (f : K →+* K') :
    jInv2 (W.map f) = f (jInv2 W) := by
  simp only [jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem curve_relation_of_congr_and_periods (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription)
    (hS : ScalarTorsionPrimeBound) (hFP : NonsquareFixedPointJIntegrality) (hIndexJ : latticeJEqJ) {F : Type} [Field F]
    [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (hDisc : W₂.Δ ≠ 0) {p : ℕ}
    (hp : p.Prime) (hEstimate4 : 144 * 480 * finrank ℚ F + 1 < p) (hcong : HasCompatibleTorsionBases W₁ W₂ p)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : IsCompatiblePeriodPair (W₁.map σ) L₁)
    (hL₂ : IsCompatiblePeriodPair (W₂.map σ) L₂) {α : ℂ} (hα : α ∈ multiplierSubgroup L₁ L₂) (hα0 : α ≠ 0)
    (hExpFactor : ¬ HasOnlyIntegerLatticeEndomorphisms W₁ σ) : HasBaseFieldLatticeMap W₁ W₂ := by
  have := Fact.mk hp
  obtain ⟨ω, t, n, hRootSpec6, hOmega8, ht, hOmegaMem9⟩ :=
    exists_quadratic_multiplier_generator (exists_nonintegral_multiplier_of_neg hL₁ hExpFactor)
  have hMulOmegaMem : ∀ β ∈ multiplierSubgroup L₁ L₂, β * ω ∈ multiplierSubgroup L₁ L₂ := fun β hβ z hz ↦ by
    rw [mul_assoc]
    exact hβ _ (hRootSpec6 z hz)
  obtain ⟨e₁, e₂, he₁, he₂, hc⟩ := exists_compatible_complex_torsion_bases hU hF W₁ W₂ hΔ₁ hDisc σ hp hcong
  have hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ multiplierSubgroup L₁ L₂, τ β ∈ multiplierSubgroup L₁ L₂ := fun τ hτ β hβ ↦
    map_lattice_multiplier_of_curves_fixed (τ := τ) hF (map_curve_eq_of_comp_embedding_eq W₁ hτ)
        (map_curve_eq_of_comp_embedding_eq W₂ hτ) hL₁ hL₂ hβ
  have hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω := by
    intro τ hτ
    have h2 : τ ω ^ 2 = t * τ ω - n := by
      have := congrArg τ hOmega8
      simpa only [map_pow, map_sub, map_mul, map_intCast] using this
    have h0 : (τ ω - ω) * (τ ω - (t - ω)) = 0 := by linear_combination h2 - hOmega8
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨N, hNBound, hDivBound⟩ := exists_common_denominator_multipliers hOmegaMem9 hα hα0
  have hRoot5 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
      ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ multiplierSubgroup L₁ L₂, τ β = u * β := fun τ hτ hFixOmega ↦
    multiplier_aut_eq_root_of_unity_mul hα hα0 hNBound hDivBound τ hFixOmega (hH τ hτ)
      (hH τ.symm (symm_comp_embedding_eq hτ))
  obtain ⟨omegaEnd, hMultiplierSpec⟩ := exists_weierstrass_point_hom_of_mul hF hL₁ hL₁ hRootSpec6
  have hN := cm_endomorphism_matrix_not_scalar hF hL₁ he₁ hOmega8 ht hOmegaMem9 hMultiplierSpec
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  by_cases hA : ∀ β ∈ multiplierSubgroup L₁ L₂,
      ∀ Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point,
      (∀ z, Ψ (weierstrassPoint _ L₁ z) = weierstrassPoint _ L₂ (β * z)) →
        ∃ a b : ZMod p, torsionHomMatrix e₁ e₂ Ψ = a • 1 + b • torsionHomMatrix e₁ e₁ omegaEnd
  ·
    have hp3 : 3 ≤ p := by omega
    have trivialData2 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
        ∀ β ∈ multiplierSubgroup L₁ L₂, τ β = β := by
      intro τ hτ hFixOmega
      obtain ⟨u, hu, huH⟩ := hRoot5 τ hτ hFixOmega
      exact galois_fixes_isogeny_multipliers hF hL₁ hL₂ hp3 he₁ he₂ hRootSpec6 hMultiplierSpec hA τ
        (map_curve_eq_of_comp_embedding_eq W₁ hτ) (map_curve_eq_of_comp_embedding_eq W₂ hτ) (hc τ _ _ hτ) hFixOmega hα hα0 hu huH
    obtain ⟨x, hx, hx0, hDepends⟩ := exists_fixed_nonzero_multiplier σ hOmega8 ht hMulOmegaMem hα hα0 hH hω trivialData2
    have halg : IsAlgebraic ℚ x :=
      period_multiplier_is_algebraic hU hF F W₁ W₂ σ x hΔ₁ hDisc ⟨L₁, L₂, hL₁, hL₂, hx⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp (mem_range_of_fixed_by_aut σ halg hDepends)
    refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, hx⟩
    rintro rfl
    exact hx0 (map_zero σ)
  ·
    push Not at hA
    obtain ⟨β₁, hβ₁, Ψ₁, hNondegenerate3, hX⟩ := hA
    have hAlgebraic23 : IsAlgebraic ℚ α :=
      period_multiplier_is_algebraic hU hF F W₁ W₂ σ α hΔ₁ hDisc ⟨L₁, L₂, hL₁, hL₂, hα⟩
    have h12 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → τ (α ^ 12) = α ^ 12 := by
      intro τ hτ hFixOmega
      obtain ⟨u, hu, huH⟩ := hRoot5 τ hτ hFixOmega
      rw [map_pow, huH α hα, mul_pow, hu, one_mul]
    obtain ⟨K, hKFinite3, hKSpec15, hSigmaBase, hOmegaMap, hAlphaProp⟩ :=
        exists_finite_extension_containing_period_data σ hOmega8 hAlgebraic23 h12
    have : NumberField K := @NumberField.mk _ _ inferInstance hKFinite3
    let f : F →+* K := σ.codRestrict K hSigmaBase
    have hf : (algebraMap K ℂ).comp f = σ := RingHom.ext fun _ ↦ rfl
    have hfix : ∀ τ : ℂ ≃+* ℂ, (∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ x) →
        (τ : ℂ →+* ℂ).comp σ = σ ∧ τ ω = ω ∧ ∀ β ∈ multiplierSubgroup L₁ L₂, τ β = β := by
      intro τ hK
      have hτ : (τ : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun x ↦ hK ⟨σ x, hSigmaBase x⟩
      have hFixOmega : τ ω = ω := hK ⟨ω, hOmegaMap⟩
      have hTauAlpha : τ α = α := hK ⟨α, hAlphaProp⟩
      obtain ⟨u, -, huH⟩ := hRoot5 τ hτ hFixOmega
      have hu1 : u = 1 :=
        mul_right_cancel₀ hα0 ((huH α hα).symm.trans (hTauAlpha.trans (one_mul α).symm))
      exact ⟨hτ, hFixOmega, fun β hβ ↦ by rw [huH β hβ, hu1, one_mul]⟩
    have hCompat : HasScalarTorsionGaloisAction (W₁.map f) p :=
      scalar_galois_action_of_complex_action hU hF W₁ hΔ₁ σ (algebraMap K ℂ) f hf hp he₁ fun τ h hK ↦ by
        obtain ⟨hτ, hFixOmega, hTauBound3⟩ := hfix τ hK
        exact galois_torsion_action_scalar_of_cm hF hL₁ hL₂ he₁ he₂ hRootSpec6 hMultiplierSpec hN hβ₁ hNondegenerate3 hX τ h
          (map_curve_eq_of_comp_embedding_eq W₂ hτ) (hc τ _ _ hτ) hFixOmega (hTauBound3 β₁ hβ₁)
    have hDeltaMap : (W₁.map f).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero f).mpr hΔ₁
    have hj : IsIntegral ℤ (jInv2 (W₁.map f)) := by
      rw [j_inv_map]
      exact (j_integral_of_not_exceptional hFP hIndexJ W₁ σ hL₁ hExpFactor).map f.toIntAlgHom
    have hle := prime_le_of_scalar_torsion_action hS (W₁.map f) hDeltaMap hp hj hCompat
    omega

end ArithmeticResults
