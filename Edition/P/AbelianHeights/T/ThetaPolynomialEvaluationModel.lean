/- Reading edition
Assembles analyticity, continuity and almost-everywhere quotient identities for
polynomials in theta functions, with nonvanishing and Jacobian analyticity lemmas, to
build a theta function field model from closure and weight hypotheses.
-/

module
public import P.AbelianHeights.R.RegularFormChartExpansionAssembly

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma eval2_hom_theta_series_apply {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => thetaSeries M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, eval₂_add] at *; rw [hp, hq]
  | mul_X p c hp => simp only [map_mul, Pi.mul_apply, eval₂_mul, eval₂_X] at *; rw [hp]; simp

private lemma rho_eq_zero_iff_theta_eval_zero {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} (hρ : isThetaRealization L i τ M F ρ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) :
    ρ P = 0 ↔ ∀ z, MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) P = 0 := by
  rw [← RingHom.mem_ker, hρ, thetaRelationIdeal, RingHom.mem_ker, funext_iff]
  simp only [eval2_hom_theta_series_apply, Pi.zero_apply]

private lemma continuous_theta_poly_eval (hAn : ThetaSeriesAnalyticity) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) {L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial (ThetaCharacteristic g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) P := by
  have h : (fun z => MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) P) =
      fun z => MvPolynomial.eval (fun c => thetaSeries M τ z c) (MvPolynomial.map i P) := by
    funext z
    rw [MvPolynomial.eval_map]
  rw [h]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun c => continuousOn_univ.mp (hAn g M τ hτ c).continuousOn)

private lemma ae_eventually_eq_theta_quotient (hAn : ThetaSeriesAnalyticity) (hFrameBound5 : nonIdealPolyAeNonzero)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) {L : Type} [Field L] (i : L →+* ℂ)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (hρ : isThetaRealization L i τ M F ρ) (P₀ Q₀ : MvPolynomial (ThetaCharacteristic g M) L) :
    ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P₀ / ρ Q₀) =ᶠ[𝓝 z]
      fun w => MvPolynomial.eval₂ i (fun c => thetaSeries M τ w c) P₀ /
        MvPolynomial.eval₂ i (fun c => thetaSeries M τ w c) Q₀ := by
  have hEvalRefl : ∀ P w, evalThetaPolynomial i τ (Equiv.refl _) (fun _ => (1 : ℂ)) P w =
      MvPolynomial.eval₂ i (fun c => thetaSeries M τ w c) P := by
    intro P w
    simp [evalThetaPolynomial]
  by_cases hRhoZero2 : ρ Q₀ = 0
  · have h0 := (rho_eq_zero_iff_theta_eval_zero hρ Q₀).1 hRhoZero2
    refine Eventually.of_forall fun z => Eventually.of_forall fun w => ?_
    beta_reduce
    rw [hRhoZero2, div_zero, h0 w, div_zero]
    unfold evalFieldElement
    split_ifs with h
    · obtain ⟨hQ, hk⟩ := h.choose_spec
      have hP : ρ h.choose.1 = 0 := (div_eq_zero_iff.mp hk.symm).resolve_right hQ
      rw [hEvalRefl, hEvalRefl, (rho_eq_zero_iff_theta_eval_zero hρ _).1 hP w, zero_div]
    · rfl
  · have hrep : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
        ρ PQ.2 ≠ 0 ∧ ρ P₀ / ρ Q₀ = ρ PQ.1 / ρ PQ.2 := ⟨(P₀, Q₀), hRhoZero2, rfl⟩
    obtain ⟨hQ, hk⟩ := hrep.choose_spec
    have hRhoZero : ρ (P₀ * hrep.choose.2 - hrep.choose.1 * Q₀) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff hRhoZero2 hQ).mp hk
    have hcz := (rho_eq_zero_iff_theta_eval_zero hρ _).1 hRhoZero
    have hnot : ∀ Q, ρ Q ≠ 0 → Q ∉ thetaRelationIdeal L i τ M := by
      intro Q hQ' hmem
      rw [← hρ, RingHom.mem_ker] at hmem
      exact hQ' hmem
    filter_upwards [hFrameBound5 g M τ hτ L i _ (hnot _ hQ), hFrameBound5 g M τ hτ L i _ (hnot _ hRhoZero2)]
      with z hz hz₀
    filter_upwards [(continuous_theta_poly_eval hAn hτ i _).continuousAt.eventually_ne hz,
      (continuous_theta_poly_eval hAn hτ i _).continuousAt.eventually_ne hz₀] with w hw hw₀
    have e := hcz w
    simp only [eval₂_sub, eval₂_mul] at e
    unfold evalFieldElement
    simp only [hrep, ↓reduceDIte, hEvalRefl]
    rw [div_eq_div_iff hw hw₀]
    linear_combination -e

private lemma rho_base_coord_ne_zero {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (hg : 0 < g) :
    ρ (X (zeroCharacteristic hM)) ≠ 0 := by
  intro h0
  have hbot : thetaFunctionField hM ρ = ⊥ := by
    rw [thetaFunctionField, IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    have hRhoX : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : ThetaCharacteristic g M)) = 0 := h0
    simp only [hRhoX, div_zero]
    exact zero_mem _
  have hmem : ((m.coord ⟨0, hg⟩ : thetaFunctionField hM ρ) : F) ∈ (⊥ : IntermediateField L F) :=
    hbot ▸ (m.coord ⟨0, hg⟩ : thetaFunctionField hM ρ).2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  have hxa : (m.coord ⟨0, hg⟩ : thetaFunctionField hM ρ) =
      algebraMap L (thetaFunctionField hM ρ) a := Subtype.ext ha.symm
  apply m.isTranscendenceBasis.1.transcendental ⟨0, hg⟩
  show IsAlgebraic L ((m.coord ⟨0, hg⟩ : thetaFunctionField hM ρ))
  rw [hxa]
  exact isAlgebraic_algebraMap a

private lemma coe_coord_ratio_eq {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (hd : ρ (X (zeroCharacteristic hM)) ≠ 0) (c b : ThetaCharacteristic g M) :
    ((thetaRatio2 hM ρ c / thetaRatio2 hM ρ b : thetaFunctionField hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  rw [IntermediateField.coe_div]
  simp only [thetaRatio2, thetaRatio2]
  exact div_div_div_cancel_right₀ hd _ _

private lemma analytic_on_theta_ratio_jacobian (hAn : ThetaSeriesAnalyticity) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (b : ThetaCharacteristic g M) (I : Fin g → ThetaCharacteristic g M) :
    AnalyticOnNhd ℂ (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b) z
        (Pi.single k 1)).det) {z | thetaSeries M τ z b ≠ 0} := by
  intro z hz
  have hAnalytic : ∀ j k : Fin g, AnalyticAt ℂ (fun z =>
      fderiv ℂ (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b) z
        (Pi.single k 1)) z := by
    intro j k
    have hf : AnalyticOnNhd ℂ (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b)
        {z | thetaSeries M τ z b ≠ 0} :=
      ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
        ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun _ h => h
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))).analyticAt _).comp
      (hf.fderiv z hz)
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hAnalytic (σ j) j)

public theorem theta_function_field_model_assembly : chartWedge_of_analytic := by
  intro hAn hFrameBound5 hSize hClosed hDerivBound g
  obtain ⟨M₁, hM₁, hD⟩ := hClosed g
  obtain ⟨M₂, hM₂, hR⟩ := hDerivBound g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm
  obtain ⟨c, hc, hcEq2⟩ :=
    hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ L i y hy F ρ hρ m hm
  refine ⟨c, hc, fun b I => ?_⟩
  obtain ⟨J, hJ9, hJEv⟩ := hSize g M hM τ hτ L i F ρ hρ m
    (fun j => thetaRatio2 hM ρ (I j) / thetaRatio2 hM ρ b)
  have hJacobianAe : ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
        (((thetaRatio2 hM ρ (I j) / thetaRatio2 hM ρ b : thetaFunctionField hM ρ)) : F))
        z (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b) z
          (Pi.single k 1)).det := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      exact Eventually.of_forall fun z => by simp [Matrix.det_isEmpty]
    have hd := rho_base_coord_ne_zero hM ρ m hg
    have hEvalAe : ∀ᵐ z, ∀ j, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
        (((thetaRatio2 hM ρ (I j) / thetaRatio2 hM ρ b : thetaFunctionField hM ρ)) : F)
          =ᶠ[𝓝 z] fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b := by
      rw [ae_all_iff]
      intro j
      rw [coe_coord_ratio_eq hM ρ hd]
      simpa using ae_eventually_eq_theta_quotient hAn hFrameBound5 hτ i ρ hρ (X (I j)) (X b)
    filter_upwards [hEvalAe] with z hz
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv_eq]
  have key : ∀ᵐ z, c * evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
      (((J : thetaFunctionField hM ρ)) : F) z =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b) z
          (Pi.single k 1)).det := by
    filter_upwards [hcEq2, hJEv, hJacobianAe] with z h1 h2 h3
    rw [← h3, ← h2, h1, mul_comm]
  refine ⟨J, hR M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ L i y hy F ρ hρ b J
    ⟨fun z => (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b) z
          (Pi.single k 1)).det / c,
      fun z hz => (analytic_on_theta_ratio_jacobian hAn hτ b I z hz).div_const, ?_⟩, hJ9, key⟩
  filter_upwards [key] with z hz
  rw [← hz, mul_div_cancel_left₀ _ hc]

end ArithmeticCore.AbelianHeights2
