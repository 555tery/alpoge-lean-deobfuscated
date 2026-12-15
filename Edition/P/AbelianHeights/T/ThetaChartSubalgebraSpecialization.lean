/- Reading edition
Proves algebraic elements of the theta function field evaluate almost everywhere to
constants, extends maximal-ideal specializations of chart subalgebras to continuous
functions on nonvanishing loci, and assembles these with input bounds.
-/

module
public import P.AbelianHeights.R.RegularFormChartExpansionAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F] {i : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}

private def thetaPolynomialEval3 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) P

private theorem eval_theta_poly_refl_one (P : MvPolynomial (ThetaCharacteristic g M) L)
    (z : Fin g → ℂ) :
    evalThetaPolynomial i τ (Equiv.refl _) (fun _ => 1) P z = thetaPolynomialEval3 i τ P z := by
  simp [evalThetaPolynomial, thetaPolynomialEval3]

private theorem eval_poly_eq_zero_of_mem_ideal {P : MvPolynomial (ThetaCharacteristic g M) L}
    (hP : P ∈ thetaRelationIdeal L i τ M) (z : Fin g → ℂ) : thetaPolynomialEval3 i τ P z = 0 := by
  have key : ∀ Q : MvPolynomial (ThetaCharacteristic g M) L,
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => thetaSeries M τ z c) Q) z = thetaPolynomialEval3 i τ Q z := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [thetaPolynomialEval3]
    | add p q hp hq => simp_all [thetaPolynomialEval3]
    | mul_X p c hp => simp_all [thetaPolynomialEval3]
  rw [thetaRelationIdeal, RingHom.mem_ker] at hP
  rw [← key, hP]
  rfl

private theorem ae_eval_poly_ne_zero (basicInput3 : nonIdealPolyAeNonzero) (hτ : sourceSiegel τ)
    (hρ : isThetaRealization L i τ M F ρ) {Q : MvPolynomial (ThetaCharacteristic g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, thetaPolynomialEval3 i τ Q z ≠ 0 := by
  have hQ' : Q ∉ thetaRelationIdeal L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact hQ
  exact basicInput3 g M τ hτ L i Q hQ'

private theorem ae_eval_field_element_div (basicInput3 : nonIdealPolyAeNonzero) (hτ : sourceSiegel τ)
    (hρ : isThetaRealization L i τ M F ρ) {P Q : MvPolynomial (ThetaCharacteristic g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      thetaPolynomialEval3 i τ P z / thetaPolynomialEval3 i τ Q z := by
  have hex : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  have hExpansion : ∀ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      thetaPolynomialEval3 i τ hex.choose.1 z / thetaPolynomialEval3 i τ hex.choose.2 z := by
    intro z
    rw [evalFieldElement]
    split_ifs
    rw [eval_theta_poly_refl_one, eval_theta_poly_refl_one]
  obtain ⟨hQ', hx⟩ := hex.choose_spec
  have hrel : hex.choose.1 * Q - P * hex.choose.2 ∈ thetaRelationIdeal L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    rw [div_eq_div_iff hQ hQ'] at hx
    exact hx.symm
  filter_upwards [ae_eval_poly_ne_zero basicInput3 hτ hρ hQ,
    ae_eval_poly_ne_zero basicInput3 hτ hρ hQ'] with z hz hz'
  have h0 := eval_poly_eq_zero_of_mem_ideal hrel z
  rw [hExpansion, div_eq_div_iff hz' hz]
  simp only [thetaPolynomialEval3, eval₂_sub, eval₂_mul] at h0 ⊢
  linear_combination h0

private theorem exists_ratio_of_mem_theta_field (hM : 0 < M) {x : F} (hx : x ∈ thetaFunctionField hM ρ) :
    ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨X c, _, h0, rfl⟩
  | algebraMap a => exact ⟨C a, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    refine ⟨P * S + R * Q, Q * S, by simp [hQ, hS], ?_⟩
    rw [div_add_div _ _ hQ hS]
    simp only [map_add, map_mul]
    ring
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    exact ⟨P * R, Q * S, by simp [hQ, hS], by rw [div_mul_div_comm]; simp⟩

private theorem ae_eval_field_element_mul (basicInput3 : nonIdealPolyAeNonzero) (hτ : sourceSiegel τ)
    (hρ : isThetaRealization L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (x * y) z =
      evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ x z *
        evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have hProdNeZero8 : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q * (ρ R / ρ S) = ρ (P * R) / ρ (Q * S) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  filter_upwards [ae_eval_field_element_div (P := P) basicInput3 hτ hρ hQ, ae_eval_field_element_div (P := R) basicInput3 hτ hρ hS,
    ae_eval_field_element_div (P := P * R) basicInput3 hτ hρ hProdNeZero8] with z h1 h2 h3
  rw [e, h1, h2, h3]
  simp only [thetaPolynomialEval3, eval₂_mul]
  rw [div_mul_div_comm]

private theorem ae_eval_field_element_add (basicInput3 : nonIdealPolyAeNonzero) (hτ : sourceSiegel τ)
    (hρ : isThetaRealization L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (x + y) z =
      evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ x z +
        evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have hProdNeZero8 : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q + ρ R / ρ S = ρ (P * S + R * Q) / ρ (Q * S) := by
    rw [div_add_div _ _ hQ hS]; simp only [map_add, map_mul]; ring
  filter_upwards [ae_eval_field_element_div (P := P) basicInput3 hτ hρ hQ, ae_eval_field_element_div (P := R) basicInput3 hτ hρ hS,
    ae_eval_field_element_div (P := P * S + R * Q) basicInput3 hτ hρ hProdNeZero8, ae_eval_poly_ne_zero basicInput3 hτ hρ hQ,
    ae_eval_poly_ne_zero basicInput3 hτ hρ hS] with z h1 h2 h3 hq hs
  rw [e, h1, h2, h3, div_add_div _ _ hq hs]
  simp only [thetaPolynomialEval3, eval₂_mul, eval₂_add]
  ring

private theorem ae_eval_field_element_algebra_map (basicInput3 : nonIdealPolyAeNonzero) (hτ : sourceSiegel τ)
    (hρ : isThetaRealization L i τ M F ρ) (a : L) :
    ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (algebraMap L F a) z = i a := by
  have h : algebraMap L F a = ρ (C a) / ρ 1 := by simp
  filter_upwards [ae_eval_field_element_div (P := C a) (Q := 1) basicInput3 hτ hρ (by simp)] with z hz
  rw [h, hz]
  simp [thetaPolynomialEval3]

private theorem analytic_on_nhd_eval_poly (hAn : ThetaSeriesAnalyticity) (hτ : sourceSiegel τ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) :
    AnalyticOnNhd ℂ (thetaPolynomialEval3 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : thetaPolynomialEval3 i τ (C a : MvPolynomial (ThetaCharacteristic g M) L) = fun _ => i a := by
      funext z; simp [thetaPolynomialEval3]
    rw [e]; exact analyticOnNhd_const
  | add p q hp hq =>
    have e : thetaPolynomialEval3 i τ (p + q) = fun z => thetaPolynomialEval3 i τ p z +
        thetaPolynomialEval3 i τ q z := by
      funext z; simp [thetaPolynomialEval3]
    rw [e]; exact hp.add hq
  | mul_X p c hp =>
    have e : thetaPolynomialEval3 i τ (p * X c) = fun z => thetaPolynomialEval3 i τ p z *
        thetaSeries M τ z c := by
      funext z; simp [thetaPolynomialEval3]
    rw [e]; exact hp.mul (hAn g M τ hτ c)

private theorem analytic_eq_zero_of_mul_eq_zero {f h : (Fin g → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hh : AnalyticOnNhd ℂ h Set.univ)
    (hfh : ∀ z, f z * h z = 0) (z₀ : Fin g → ℂ) (hz₀ : f z₀ ≠ 0) : ∀ z, h z = 0 := by
  have hRealization : h =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(hf z₀ (Set.mem_univ _)).continuousAt.eventually_ne hz₀] with z hz
    exact (mul_eq_zero.1 (hfh z)).resolve_left hz
  intro z
  exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z₀)
    hRealization (Set.mem_univ z)

private theorem exists_eq_zero_of_prod_analytic_zero {ι : Type} (S : Finset ι)
    (u : ι → (Fin g → ℂ) → ℂ) (hu : ∀ r, AnalyticOnNhd ℂ (u r) Set.univ)
    (h : ∀ z, ∏ r ∈ S, u r z = 0) : ∃ r ∈ S, ∀ z, u r z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd (h 0) (by simp)
  | @insert a s ha ih =>
    by_cases h0 : ∀ z, u a z = 0
    · exact ⟨a, Finset.mem_insert_self a s, h0⟩
    push Not at h0
    obtain ⟨z₀, hz₀⟩ := h0
    have hProdBound : AnalyticOnNhd ℂ (fun z => ∏ r ∈ s, u r z) Set.univ := by
      have := Finset.analyticOnNhd_prod (𝕜 := ℂ) s (fun r _ => hu r)
      convert this using 1
      funext z
      simp [Finset.prod_apply]
    obtain ⟨r, hr, hr0⟩ := ih (analytic_eq_zero_of_mul_eq_zero (hu a) hProdBound
      (fun z => by rw [← Finset.prod_insert (f := fun r => u r z) ha]; exact h z) z₀ hz₀)
    exact ⟨r, Finset.mem_insert_of_mem hr, hr0⟩

private theorem ae_eval_field_element_const_of_alg (hAn : ThetaSeriesAnalyticity) (basicInput3 : nonIdealPolyAeNonzero)
    (hτ : sourceSiegel τ) (hρ : isThetaRealization L i τ M F ρ) {x : F}
    (hx : ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (halg : IsAlgebraic L x) :
    ∃ r : ℂ, ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ x z = r := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨p, hp0, hpx⟩ := halg
  set d := p.natDegree
  set R : MvPolynomial (ThetaCharacteristic g M) L :=
    ∑ n ∈ Finset.range (d + 1), C (p.coeff n) * P ^ n * Q ^ (d - n) with hR
  have hRhoBound20 : ρ R = 0 := by
    have key : ρ R = ρ Q ^ d * Polynomial.aeval (ρ P / ρ Q) p := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, hR, map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.algHom_C, Algebra.smul_def, div_pow,
        ← pow_mul_pow_sub (ρ Q) hn']
      field_simp
    rw [key, hpx, mul_zero]
  have hmem : R ∈ thetaRelationIdeal L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact hRhoBound20
  have imported_bound_spec : ∀ z, ∑ n ∈ Finset.range (d + 1), i (p.coeff n) * thetaPolynomialEval3 i τ P z ^ n *
      thetaPolynomialEval3 i τ Q z ^ (d - n) = 0 := by
    intro z
    have h0 := eval_poly_eq_zero_of_mem_ideal hmem z
    simpa [hR, thetaPolynomialEval3, MvPolynomial.eval₂_sum] using h0
  have hp' : p.map i ≠ 0 := Polynomial.map_ne_zero hp0
  have hRoot5 : ∀ z, thetaPolynomialEval3 i τ Q z ≠ 0 →
      (p.map i).eval (thetaPolynomialEval3 i τ P z / thetaPolynomialEval3 i τ Q z) = 0 := by
    intro z hz
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective i.injective]
    have e : ∑ n ∈ Finset.range (d + 1), (p.map i).coeff n *
        (thetaPolynomialEval3 i τ P z / thetaPolynomialEval3 i τ Q z) ^ n =
        (thetaPolynomialEval3 i τ Q z ^ d)⁻¹ * ∑ n ∈ Finset.range (d + 1), i (p.coeff n) *
          thetaPolynomialEval3 i τ P z ^ n * thetaPolynomialEval3 i τ Q z ^ (d - n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [Polynomial.coeff_map, div_pow, ← pow_mul_pow_sub (thetaPolynomialEval3 i τ Q z) hn']
      field_simp
    rw [e, imported_bound_spec z, mul_zero]
  have hPa := analytic_on_nhd_eval_poly (i := i) hAn hτ P
  have hQa := analytic_on_nhd_eval_poly (i := i) hAn hτ Q
  have hPc : Continuous (thetaPolynomialEval3 i τ P) := continuousOn_univ.1 hPa.continuousOn
  have hDenPos : Continuous (thetaPolynomialEval3 i τ Q) := continuousOn_univ.1 hQa.continuousOn
  set S := (p.map i).roots.toFinset
  have hG : ∀ z, ∏ r ∈ S, (thetaPolynomialEval3 i τ P z - r * thetaPolynomialEval3 i τ Q z) = 0 := by
    have hcont : Continuous fun z =>
        ∏ r ∈ S, (thetaPolynomialEval3 i τ P z - r * thetaPolynomialEval3 i τ Q z) :=
      continuous_finsetProd _ fun r _ => hPc.sub (continuous_const.mul hDenPos)
    have hae : (fun z => ∏ r ∈ S, (thetaPolynomialEval3 i τ P z - r * thetaPolynomialEval3 i τ Q z))
        =ᵐ[volume] fun _ => 0 := by
      filter_upwards [ae_eval_poly_ne_zero basicInput3 hτ hρ hQ] with z hz
      apply Finset.prod_eq_zero (i := thetaPolynomialEval3 i τ P z / thetaPolynomialEval3 i τ Q z)
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp']
        exact hRoot5 z hz
      · rw [div_mul_cancel₀ _ hz, sub_self]
    intro z
    exact congrFun ((Continuous.ae_eq_iff_eq (μ := volume) hcont continuous_const).1 hae) z
  obtain ⟨r, -, hr⟩ := exists_eq_zero_of_prod_analytic_zero S
    (fun r z => thetaPolynomialEval3 i τ P z - r * thetaPolynomialEval3 i τ Q z)
    (fun r => hPa.sub (analyticOnNhd_const.mul hQa)) hG
  refine ⟨r, ?_⟩
  filter_upwards [ae_eval_field_element_div (P := P) basicInput3 hτ hρ hQ,
    ae_eval_poly_ne_zero basicInput3 hτ hρ hQ] with z h1 hz
  rw [h1, div_eq_iff hz]
  linear_combination hr z

private theorem exists_alg_closure_const_embedding (hAn : ThetaSeriesAnalyticity) (basicInput3 : nonIdealPolyAeNonzero)
    (hτ : sourceSiegel τ) (hρ : isThetaRealization L i τ M F ρ) (hM : 0 < M) :
    ∃ ψ : algebraicClosure L (thetaFunctionField hM ρ) →+* ℂ,
      (∀ x : algebraicClosure L (thetaFunctionField hM ρ), ∀ᵐ z,
        evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
          (((x : thetaFunctionField hM ρ)) : F) z = ψ x) ∧
      ∀ a : L, ψ (algebraMap L _ a) = i a := by
  have hrep : ∀ x : thetaFunctionField hM ρ, ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => exists_ratio_of_mem_theta_field hM x.2
  have hconst : ∀ x : algebraicClosure L (thetaFunctionField hM ρ), ∃ r : ℂ, ∀ᵐ z,
      evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (((x : thetaFunctionField hM ρ)) : F) z =
        r := by
    intro x
    have h1 : IsAlgebraic L (x : thetaFunctionField hM ρ) := mem_algebraicClosure_iff.1 x.2
    have h2 : IsAlgebraic L ((x : thetaFunctionField hM ρ) : F) :=
      IntermediateField.isAlgebraic_iff.1 h1
    exact ae_eval_field_element_const_of_alg hAn basicInput3 hτ hρ (hrep x) h2
  choose constVal hConstAe using hconst
  have hNonzero : (ae (volume : Measure (Fin g → ℂ))).NeBot :=
    ae_neBot.2 (NeZero.ne _)
  have eqc : ∀ r s : ℂ, (∀ᵐ _z : Fin g → ℂ, r = s) → r = s := fun r s h => h.exists.choose_spec
  refine ⟨{ toFun := constVal, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    hConstAe, ?_⟩
  · apply eqc
    filter_upwards [hConstAe 1, ae_eval_field_element_algebra_map basicInput3 hτ hρ (1 : L)] with z h1 h2
    rw [← h1, show (((1 : algebraicClosure L (thetaFunctionField hM ρ)) :
      thetaFunctionField hM ρ) : F) = algebraMap L F 1 by simp, h2, map_one]
  · intro x y
    show constVal (x * y) = constVal x * constVal y
    apply eqc
    filter_upwards [hConstAe (x * y), hConstAe x, hConstAe y, ae_eval_field_element_mul basicInput3 hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · show constVal 0 = 0
    apply eqc
    filter_upwards [hConstAe 0, ae_eval_field_element_algebra_map basicInput3 hτ hρ (0 : L)] with z h1 h2
    rw [← h1, show (((0 : algebraicClosure L (thetaFunctionField hM ρ)) :
      thetaFunctionField hM ρ) : F) = algebraMap L F 0 by simp, h2, map_zero]
  · intro x y
    show constVal (x + y) = constVal x + constVal y
    apply eqc
    filter_upwards [hConstAe (x + y), hConstAe x, hConstAe y, ae_eval_field_element_add basicInput3 hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · intro a
    show constVal (algebraMap L _ a) = i a
    apply eqc
    filter_upwards [hConstAe (algebraMap L _ a), ae_eval_field_element_algebra_map basicInput3 hτ hρ a] with z h1 h2
    rw [← h1, ← h2]
    rfl

private theorem exists_ring_hom_vanishing_on_maximal {C A : Type} [Field C] [CommRing A] [Algebra C A]
    [Algebra.FiniteType C A] (m : Ideal A) [m.IsMaximal] (ψ : C →+* ℂ) :
    ∃ φ : A →+* ℂ, (∀ x, φ (algebraMap C A x) = ψ x) ∧ ∀ k ∈ m, φ k = 0 := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType C (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C m)
      (Ideal.Quotient.mkₐ_surjective C m)
  have : Module.Finite C (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  let _ : Algebra C ℂ := ψ.toAlgebra
  let lift : (A ⧸ m) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨lift.toRingHom.comp (Ideal.Quotient.mk m), fun x => ?_, fun k hk => ?_⟩
  · show lift (Ideal.Quotient.mk m (algebraMap C A x)) = ψ x
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact lift.commutes x
  · show lift (Ideal.Quotient.mk m k) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hk, map_zero]

private theorem exists_chart_specialization_on_max (hAn : ThetaSeriesAnalyticity) (basicInput3 : nonIdealPolyAeNonzero)
    (hτ : sourceSiegel τ) (hρ : isThetaRealization L i τ M F ρ) (hM : 0 < M) (b : ThetaCharacteristic g M)
    (m : Ideal (chartRing hM ρ b)) [m.IsMaximal] :
    ∃ φ : chartRing hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a) ∧
      (∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
        ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
          (((k : thetaFunctionField hM ρ)) : F) z = φ k) ∧
      ∀ k ∈ m, φ k = 0 := by
  classical
  obtain ⟨ψ, hψ, hComp15⟩ := exists_alg_closure_const_embedding hAn basicInput3 hτ hρ hM
  have hCA : ∀ x : algebraicClosure L (thetaFunctionField hM ρ),
      (x : thetaFunctionField hM ρ) ∈ chartRing hM ρ b := fun x =>
    Algebra.subset_adjoin (Set.mem_union_left _ (mem_algebraicClosure_iff.1 x.2))
  let ι : algebraicClosure L (thetaFunctionField hM ρ) →+* chartRing hM ρ b :=
    { toFun := fun x => ⟨x, hCA x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra (algebraicClosure L (thetaFunctionField hM ρ)) (chartRing hM ρ b) :=
    ι.toAlgebra
  have : Algebra.FiniteType (algebraicClosure L (thetaFunctionField hM ρ))
      (chartRing hM ρ b) := by
    refine ⟨⟨Finset.univ.image fun c =>
      (⟨_, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ : chartRing hM ρ b), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨c, rfl⟩
      · change algebraMap (algebraicClosure L (thetaFunctionField hM ρ)) _
          ⟨x, mem_algebraicClosure_iff.2 hx⟩ ∈ _
        exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩))
    | algebraMap a =>
      change algebraMap (algebraicClosure L (thetaFunctionField hM ρ)) _
        ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap a)⟩ ∈ _
      exact Subalgebra.algebraMap_mem _ _
    | add x y hx hy ihx ihy =>
      change (⟨x, hx⟩ + ⟨y, hy⟩ : chartRing hM ρ b) ∈ _
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      change (⟨x, hx⟩ * ⟨y, hy⟩ : chartRing hM ρ b) ∈ _
      exact mul_mem ihx ihy
  obtain ⟨φ, hPhiIota, hKerIff5⟩ := exists_ring_hom_vanishing_on_maximal m ψ
  refine ⟨φ, fun a => (hPhiIota _).trans (hComp15 a), fun k hk => ?_, hKerIff5⟩
  filter_upwards [hψ ⟨(k : thetaFunctionField hM ρ), mem_algebraicClosure_iff.2 hk⟩] with z hz
  rw [hz]
  exact (hPhiIota _).symm

private theorem exists_continuous_extension_on_chart (hAn : ThetaSeriesAnalyticity) (basicInput3 : nonIdealPolyAeNonzero)
    (hτ : sourceSiegel τ) (hρ : isThetaRealization L i τ M F ρ) (hM : 0 < M) {b : ThetaCharacteristic g M}
    (φ : chartRing hM ρ b →+* ℂ)
    (hPhiSpec7 : ∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
      ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : thetaFunctionField hM ρ)) : F) z = φ k)
    {z₀ : Fin g → ℂ} (hz₀ : thetaSeries M τ z₀ b ≠ 0)
    (hPhiEval9 : ∀ c, φ ⟨thetaRatio2 hM ρ c / thetaRatio2 hM ρ b,
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
        thetaSeries M τ z₀ c / thetaSeries M τ z₀ b)
    (k : chartRing hM ρ b) :
    ∃ G : (Fin g → ℂ) → ℂ, ContinuousOn G {z | thetaSeries M τ z b ≠ 0} ∧ G z₀ = φ k ∧
      ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : thetaFunctionField hM ρ)) : F) z = G z := by
  have hrep : ∀ x : thetaFunctionField hM ρ, ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => exists_ratio_of_mem_theta_field hM x.2
  have hθ : ∀ c, Continuous fun z => thetaSeries M τ z c := fun c =>
    continuousOn_univ.1 (hAn g M τ hτ c).continuousOn
  have hb : thetaRatio2 hM ρ b ≠ 0 := by
    intro h0
    have e : (⟨thetaRatio2 hM ρ b / thetaRatio2 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : chartRing hM ρ b) = 0 :=
      Subtype.ext (by simp [h0])
    have := hPhiEval9 b
    rw [e, map_zero, div_self hz₀] at this
    exact zero_ne_one this
  have hbF : ρ (X b) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ≠ 0 := by
    intro h0
    apply hb
    exact Subtype.ext h0
  obtain ⟨hBAux2, hXZero⟩ := div_ne_zero_iff.1 hbF
  obtain ⟨x, hx⟩ := k
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, rfl⟩
    · exact ⟨fun _ => φ ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩,
        continuousOn_const, rfl, hPhiSpec7 ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩ hx⟩
    · refine ⟨fun z => thetaSeries M τ z c / thetaSeries M τ z b,
        (hθ c).continuousOn.div (hθ b).continuousOn fun z hz => hz, (hPhiEval9 c).symm, ?_⟩
      have e : (((thetaRatio2 hM ρ c / thetaRatio2 hM ρ b : thetaFunctionField hM ρ)) :
          F) = ρ (X c) / ρ (X b) := by
        rw [IntermediateField.coe_div]
        exact div_div_div_cancel_right₀ hXZero _ _
      filter_upwards [ae_eval_field_element_div (P := X c) basicInput3 hτ hρ hBAux2] with z hz
      rw [e, hz]
      simp [thetaPolynomialEval3]
  | algebraMap a =>
    exact ⟨fun _ => φ ⟨_, Subalgebra.algebraMap_mem _ a⟩, continuousOn_const, rfl,
      hPhiSpec7 _ (isAlgebraic_algebraMap a)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z + G₂ z, hc₁.add hc₂, ?_, ?_⟩
    · show G₁ z₀ + G₂ z₀ = φ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, ae_eval_field_element_add basicInput3 hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl
  | mul x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z * G₂ z, hc₁.mul hc₂, ?_, ?_⟩
    · show G₁ z₀ * G₂ z₀ = φ (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, ae_eval_field_element_mul basicInput3 hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl

private theorem continuous_on_theta_ratio_jacobian (hAn : ThetaSeriesAnalyticity) (hτ : sourceSiegel τ)
    (b : ThetaCharacteristic g M) (I : Fin g → ThetaCharacteristic g M) :
    ContinuousOn (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b) z
        (Pi.single k 1)).det) {z | thetaSeries M τ z b ≠ 0} := by
  have hDivBound : ∀ j, AnalyticOnNhd ℂ
      (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b)
      {z | thetaSeries M τ z b ≠ 0} := fun j =>
    ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
      ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun z hz => hz
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.matrix_det (continuous_matrix fun j k => ?_)
  exact continuousOn_iff_continuous_domRestrict.1
    (((hDivBound j).fderiv.continuousOn).clm_apply continuousOn_const)

theorem theta_chart_specialization_assembly : wedgesUnit_of_analytic := by
  intro hAn basicInput3 hAnalyticInput hPointBounds2 hInvSize g
  obtain ⟨M₁, hM₁, hAnalyticBound⟩ := hAnalyticInput g
  obtain ⟨M₂, hM₂, hPointBound5⟩ := hPointBounds2 g
  obtain ⟨M₃, hMThree, hInvSizeBound⟩ := hInvSize g
  refine ⟨M₁ * M₂ * M₃, by positivity, ?_⟩
  intro M hM hDivEq2 τ hτ L _ _ i y hy F _ _ ρ hρ m hm b
  have d₁ : M₁ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_right M₁ M₂) M₃).trans hDivEq2
  have d₂ : M₂ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_left M₂ M₁) M₃).trans hDivEq2
  have d₃ : M₃ ∣ M := (dvd_mul_left M₃ _).trans hDivEq2
  obtain ⟨c, hc0, hbAux4⟩ := hInvSizeBound M hM d₃ τ hτ L i y hy F ρ hρ m hm
  choose lifts3 hLiftMem11 hLiftSpec22 hJEv using hbAux4 b
  let terms : (Fin g → ThetaCharacteristic g M) → chartRing hM ρ b := fun I => ⟨lifts3 I, hLiftMem11 I⟩
  have hunit : Ideal.span (Set.range terms) = ⊤ := by
    by_contra hNonzero
    obtain ⟨m', hm', hle⟩ := Ideal.exists_le_maximal _ hNonzero
    obtain ⟨φ, hInjective5, hPhiSpec7, hKerIff5⟩ := exists_chart_specialization_on_max hAn basicInput3 hτ hρ hM b m'
    obtain ⟨z₀, hz₀, hPhiEval9⟩ := hPointBound5 M hM d₂ τ hτ L i y hy F ρ hρ b φ hInjective5 hPhiSpec7
    obtain ⟨I, hDetAux4⟩ := hAnalyticBound M hM d₁ τ hτ b z₀ hz₀
    obtain ⟨G, hGAux, hGZero2, hGVanish⟩ :=
      exists_continuous_extension_on_chart hAn basicInput3 hτ hρ hM φ hPhiSpec7 hz₀ hPhiEval9 (terms I)
    have hU : IsOpen {z | thetaSeries M τ z b ≠ 0} :=
      isOpen_ne_fun (continuousOn_univ.1 (hAn g M τ hτ b).continuousOn) continuous_const
    have hae : (fun z => c * G z) =ᵐ[volume.restrict {z | thetaSeries M τ z b ≠ 0}]
        fun z => (Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b) z
            (Pi.single k 1)).det := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hGVanish, hJEv I] with z h₁ h₂
      rw [← h₁]
      exact h₂
    have hMonoEq : ContinuousOn (fun z => c * G z) {z | thetaSeries M τ z b ≠ 0} :=
      continuousOn_const.mul hGAux
    have heq : c * G z₀ = _ := Measure.eqOn_open_of_ae_eq hae hU hMonoEq
      (continuous_on_theta_ratio_jacobian hAn hτ b I) hz₀
    have hZeroTerm : φ (terms I) = 0 := hKerIff5 _ (hle (Ideal.subset_span ⟨I, rfl⟩))
    rw [hGZero2, hZeroTerm, mul_zero] at heq
    exact hDetAux4 heq.symm
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hunit
  obtain ⟨a, ha⟩ := hunit
  let e := Fintype.equivFin (Fin g → ThetaCharacteristic g M)
  refine ⟨Fintype.card (Fin g → ThetaCharacteristic g M), fun k => (a (e.symm k) : _),
    fun k => lifts3 (e.symm k), fun k => e.symm k, fun k => ⟨(a (e.symm k)).2, hLiftMem11 _, hLiftSpec22 _⟩, ?_⟩
  have h1 := congrArg (fun x : chartRing hM ρ b => (x : thetaFunctionField hM ρ)) ha
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, OneMemClass.coe_one] at h1
  rw [← h1]
  exact Equiv.sum_comp e.symm (fun I => (a I : thetaFunctionField hM ρ) * lifts3 I)

end ArithmeticCore.AbelianHeights2
