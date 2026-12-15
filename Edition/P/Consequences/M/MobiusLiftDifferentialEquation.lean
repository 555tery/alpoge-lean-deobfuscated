/- Reading edition
Uses third-order chain rules and the vanishing Schwarzian numerator of a Möbius
transformation to derive the local differential equation for an analytic lift of modular
j.
-/

module
public import P.Consequences.J.JFunctionThirdOrderEquation

@[expose] public section

namespace ArithmeticResults

open PowerSeries Complex Filter Topology

private lemma deriv_comp_through_third {f g : ℂ → ℂ} {z : ℂ} (hg : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w)
    (hf : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (g w)) :
    deriv (f ∘ g) z = deriv f (g z) * deriv g z ∧
    deriv (deriv (f ∘ g)) z =
      deriv (deriv f) (g z) * deriv g z ^ 2 + deriv f (g z) * deriv (deriv g) z ∧
    deriv (deriv (deriv (f ∘ g))) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
  have hfg := hg.and hf
  have h1 : deriv (f ∘ g) =ᶠ[𝓝 z] fun w ↦ deriv f (g w) * deriv g w := by
    filter_upwards [hfg] with w hw
    exact deriv_comp w hw.2.differentiableAt hw.1.differentiableAt
  have h2 : deriv (fun w ↦ deriv f (g w) * deriv g w) =ᶠ[𝓝 z] fun w ↦
      deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w := by
    filter_upwards [hfg] with w hw
    have e1 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g w) * deriv g w) w :=
      hw.2.deriv.differentiableAt.hasDerivAt.comp w hw.1.differentiableAt.hasDerivAt
    have e2 : HasDerivAt (deriv g) (deriv (deriv g) w) w := hw.1.deriv.differentiableAt.hasDerivAt
    have e3 : HasDerivAt (fun w ↦ deriv f (g w) * deriv g w)
        (deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w) w := by
      convert e1.mul e2 using 1
      ring
    exact e3.deriv
  have h3 : deriv (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
      deriv f (g w) * deriv (deriv g) w) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
    obtain ⟨hzSpec3, hfz⟩ := hfg.self_of_nhds
    have a1 : HasDerivAt (fun w ↦ deriv (deriv f) (g w))
        (deriv (deriv (deriv f)) (g z) * deriv g z) z :=
      hfz.deriv.deriv.differentiableAt.hasDerivAt.comp z hzSpec3.differentiableAt.hasDerivAt
    have a2 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g z) * deriv g z) z :=
      hfz.deriv.differentiableAt.hasDerivAt.comp z hzSpec3.differentiableAt.hasDerivAt
    have a3 : HasDerivAt (deriv g) (deriv (deriv g) z) z := hzSpec3.deriv.differentiableAt.hasDerivAt
    have hMulLeftLe : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) z) z :=
      hzSpec3.deriv.deriv.differentiableAt.hasDerivAt
    have hMulRightLe : HasDerivAt (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
        deriv f (g w) * deriv (deriv g) w)
        (deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
          3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
          deriv f (g z) * deriv (deriv (deriv g)) z) z := by
      convert (a1.mul (a3.pow 2)).add (a2.mul hMulLeftLe) using 1
      simp only [Pi.pow_apply]
      push_cast
      ring
    exact hMulRightLe.deriv
  exact ⟨h1.eq_of_nhds, h1.deriv_eq.trans h2.eq_of_nhds, (h1.deriv.trans h2).deriv_eq.trans h3⟩

private lemma mobius_schwarzian_numerator_eq_zero {a b c d : ℤ} {z : ℂ} (hz : (c : ℂ) * z + d ≠ 0) :
    2 * deriv (integerMobiusTransform a b c d) z * deriv (deriv (deriv (integerMobiusTransform a b c d))) z -
      3 * deriv (deriv (integerMobiusTransform a b c d)) z ^ 2 = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = (a : ℂ) * d - b * c := ⟨_, rfl⟩
  have ev : ∀ᶠ w in 𝓝 z, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) z).eventually_ne hz
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w + d) c w := fun w ↦ by
    simpa using ((hasDerivAt_id' w).const_mul (c : ℂ)).add_const (d : ℂ)
  have h1 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (integerMobiusTransform a b c d) (δ / ((c : ℂ) * w + d) ^ 2) w := fun w hw ↦ by
    have ha : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w + b) a w := by
      simpa using ((hasDerivAt_id' w).const_mul (a : ℂ)).add_const (b : ℂ)
    have := ha.div (hl w) hw
    convert this using 1
    · funext τ
      rfl
    · rw [hδ]
      ring
  have h2 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2)
        (-2 * c * δ / ((c : ℂ) * w + d) ^ 3) w := fun w hw ↦ by
    have := (hasDerivAt_const w δ).div ((hl w).pow 2) (pow_ne_zero 2 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have h3 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3)
        (6 * c ^ 2 * δ / ((c : ℂ) * w + d) ^ 4) w := fun w hw ↦ by
    have := (hasDerivAt_const w (-2 * c * δ)).div ((hl w).pow 3) (pow_ne_zero 3 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have hKPow : deriv (integerMobiusTransform a b c d) =ᶠ[𝓝 z] fun w ↦ δ / ((c : ℂ) * w + d) ^ 2 := by
    filter_upwards [ev] with w hw using (h1 w hw).deriv
  have E2 : deriv (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2) =ᶠ[𝓝 z]
      fun w ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3 := by
    filter_upwards [ev] with w hw using (h2 w hw).deriv
  rw [hKPow.eq_of_nhds, hKPow.deriv_eq, (h2 z hz).deriv, (hKPow.deriv.trans E2).deriv_eq, (h3 z hz).deriv]
  field_simp
  ring

private lemma integer_mobius_transform_im (a b c d : ℤ) (z : ℂ) :
    (integerMobiusTransform a b c d z).im = ((a : ℝ) * d - b * c) * z.im / Complex.normSq (c * z + d) := by
  simp only [integerMobiusTransform, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

private lemma lift_residual_of_chain_identities {x y d1 d2 d3 e1 e2 e3 m1 rho_inv_mul_rho hBound2_2 p1 p2 hStep16 : ℂ}
    (r1 : p1 * d1 = e1 * m1) (r2 : p2 * d1 ^ 2 + p1 * d2 = e2 * m1 ^ 2 + e1 * rho_inv_mul_rho)
    (hImageEq2 : hStep16 * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3 =
      e3 * m1 ^ 3 + 3 * e2 * m1 * rho_inv_mul_rho + e1 * hBound2_2)
    (s1 : (2 * d1 * d3 - 3 * d2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2) +
      d1 ^ 4 * (x ^ 2 - 1968 * x + 2654208) = 0)
    (s2 : (2 * e1 * e3 - 3 * e2 ^ 2) * (y ^ 2 * (y - 1728) ^ 2) +
      e1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) = 0)
    (hMeasB : 2 * m1 * hBound2_2 - 3 * rho_inv_mul_rho ^ 2 = 0) (hd : d1 ≠ 0) :
    (2 * p1 * hStep16 - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) = 0 := by
  have key : ((2 * p1 * hStep16 - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)) * d1 ^ 4 = 0 := by
    linear_combination (m1 ^ 4 * (x ^ 2 * (x - 1728) ^ 2)) * s2 +
      (e1 ^ 2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2)) * hMeasB -
      (p1 ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * s1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
          (hStep16 * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3) +
        (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) *
          ((p1 * d1) ^ 3 + (p1 * d1) ^ 2 * (e1 * m1) + (p1 * d1) * (e1 * m1) ^ 2 +
            (e1 * m1) ^ 3)) * r1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) * (e1 * m1)) * hImageEq2 -
      (3 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
        ((p2 * d1 ^ 2 + p1 * d2) + (e2 * m1 ^ 2 + e1 * rho_inv_mul_rho))) * r2
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero 4 hd)

theorem lift_residual_vanishes_of_mobius {j₀ : ℂ} {ψ : ℂ → ℂ} {τ₀ : ℂ} {a b c d : ℤ}
    (hTauHalf : 0 < τ₀.im) (hDetAux4 : 0 < a * d - b * c) (hj : complexModularJ τ₀ = j₀)
    (hψ : AnalyticAt ℂ ψ 0)
    (hrel : ∀ᶠ τ in 𝓝 τ₀, complexModularJ (integerMobiusTransform a b c d τ) = j₀ + ψ (complexModularJ τ - j₀))
    (hnc : ∀ᶠ τ in 𝓝[≠] τ₀, complexModularJ τ ≠ j₀) :
    ∀ᶠ s in 𝓝 0, adaptedLiftDifferentialResidual j₀ ψ s = 0 := by
  have hGramUpper : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have hImEq := congrArg Complex.im h
    have hTailBound := congrArg Complex.re h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.add_re, Complex.mul_re, Complex.zero_im, Complex.zero_re] at hImEq hTailBound
    have hc : (c : ℝ) = 0 := by
      have : (c : ℝ) * τ₀.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hTauHalf.ne'
    have hd : (d : ℝ) = 0 := by rw [hc] at hTailBound; linarith
    have hc' : c = 0 := by exact_mod_cast hc
    have hd' : d = 0 := by exact_mod_cast hd
    simp [hc', hd'] at hDetAux4
  have hImPos4 : 0 < (integerMobiusTransform a b c d τ₀).im := by
    rw [integer_mobius_transform_im]
    have hdet' : (0 : ℝ) < (a : ℝ) * d - b * c := by exact_mod_cast hDetAux4
    exact div_pos (mul_pos hdet' hTauHalf) (Complex.normSq_pos.mpr hcd)
  have hMobAnalytic : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 → AnalyticAt ℂ (integerMobiusTransform a b c d) w := fun w hw ↦ by
    unfold integerMobiusTransform
    exact (by fun_prop : AnalyticAt ℂ (fun τ : ℂ ↦ (a : ℂ) * τ + b) w).div (by fun_prop) hw
  have hMobCont : ContinuousAt (integerMobiusTransform a b c d) τ₀ := (hMobAnalytic τ₀ hcd).continuousAt
  have hEBound : ∀ᶠ w in 𝓝 τ₀, 0 < w.im := hGramUpper.mem_nhds hTauHalf
  have hTwoLeE : ∀ᶠ w in 𝓝 τ₀, 0 < (integerMobiusTransform a b c d w).im := hMobCont.eventually (hGramUpper.mem_nhds hImPos4)
  have hEThree : ∀ᶠ w in 𝓝 τ₀, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) τ₀).eventually_ne hcd
  have hNearTau := analyticAt_jOnComplex hTauHalf
  have hJTendsto : Tendsto (fun w ↦ complexModularJ w - j₀) (𝓝 τ₀) (𝓝 0) := by
    have : ContinuousAt (fun w ↦ complexModularJ w - j₀) τ₀ :=
      hNearTau.continuousAt.sub continuousAt_const
    simpa [hj] using this.tendsto
  have hEAux2 : ∀ᶠ w in 𝓝 τ₀, AnalyticAt ℂ ψ (complexModularJ w - j₀) :=
    hJTendsto.eventually hψ.eventually_analyticAt
  have hBasicBound : ∀ᶠ w in 𝓝[≠] τ₀, deriv complexModularJ w ≠ 0 := by
    rcases hNearTau.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and hEBound)
      have hconst : ∀ x ∈ Metric.ball τ₀ ε, complexModularJ x = j₀ := fun x hx ↦ by
        rw [← hj]
        exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball τ₀ ε).isPreconnected
          (fun w hw ↦ (analyticAt_jOnComplex (hball w hw).2).differentiableAt
            |>.differentiableWithinAt) (fun w hw ↦ (hball w hw).1) hx (Metric.mem_ball_self hε)
      obtain ⟨x, hx1, hx2⟩ :=
        (hnc.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ₀ hε))).exists
      exact hx1 (hconst x hx2)
    · exact h
  have hMainBound : ∀ᶠ τ in 𝓝[≠] τ₀, adaptedLiftDifferentialResidual j₀ ψ (complexModularJ τ - j₀) = 0 := by
    have hRealization := (hEBound.and (hTwoLeE.and (hEThree.and (hEAux2.and hrel)))).eventually_nhds
    filter_upwards [nhdsWithin_le_nhds hRealization, hBasicBound] with τ hτ hd
    obtain ⟨hTauIm, hScaledAuxBound, hDTau2, -, hSizeAux16⟩ := hτ.self_of_nhds
    have hgs : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (fun w ↦ complexModularJ w - j₀) w :=
      hτ.mono fun w hw ↦ (analyticAt_jOnComplex hw.1).sub analyticAt_const
    have hFrameEstimate : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ ψ ((fun w ↦ complexModularJ w - j₀) w) :=
      hτ.mono fun w hw ↦ hw.2.2.2.1
    have hMemSpan : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (integerMobiusTransform a b c d) w :=
      hτ.mono fun w hw ↦ hMobAnalytic w hw.2.2.1
    have hfM : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ complexModularJ (integerMobiusTransform a b c d w) :=
      hτ.mono fun w hw ↦ analyticAt_jOnComplex hw.2.1
    obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results⟩ := deriv_comp_through_third hgs hFrameEstimate
    obtain ⟨k1_2, k2, hLower8⟩ := deriv_comp_through_third hMemSpan hfM
    have hs2 : deriv (fun w ↦ complexModularJ w - j₀) = deriv complexModularJ :=
      funext fun x ↦ deriv_sub_const j₀
    have hD : deriv (fun w ↦ (complexModularJ ∘ integerMobiusTransform a b c d) w - j₀) =
        deriv (complexModularJ ∘ integerMobiusTransform a b c d) := funext fun x ↦ deriv_sub_const j₀
    have hE : (ψ ∘ fun w ↦ complexModularJ w - j₀) =ᶠ[𝓝 τ]
        fun w ↦ (complexModularJ ∘ integerMobiusTransform a b c d) w - j₀ :=
      hτ.mono fun w hw ↦ by
        simp only [Function.comp_apply, hw.2.2.2.2]
        ring
    have hFirstProduct := hE.deriv_eq
    have hSecondProduct := hE.deriv.deriv_eq
    have hDeltaLe4 := hE.deriv.deriv.deriv_eq
    rw [hD] at hFirstProduct hSecondProduct hDeltaLe4
    rw [hs2] at c1 c2 finiteness_branch_of_auxiliary_results
    have hx : j₀ + (complexModularJ τ - j₀) = complexModularJ τ := by ring
    have S1 := jOnComplex_schwarzian_equation hTauIm
    have WeightedMaximum := jOnComplex_schwarzian_equation hScaledAuxBound
    have hMeasB := mobius_schwarzian_numerator_eq_zero (a := a) (b := b) hDTau2
    unfold adaptedLiftDifferentialResidual
    rw [hx, ← hSizeAux16]
    exact lift_residual_of_chain_identities (c1.symm.trans (hFirstProduct.trans k1_2)) (c2.symm.trans (hSecondProduct.trans k2))
      (finiteness_branch_of_auxiliary_results.symm.trans (hDeltaLe4.trans hLower8)) S1 WeightedMaximum hMeasB hd
  have han : AnalyticAt ℂ (adaptedLiftDifferentialResidual j₀ ψ) 0 := by
    have h1 := hψ.deriv
    have h2 := h1.deriv
    have h3 := h2.deriv
    unfold adaptedLiftDifferentialResidual
    fun_prop
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h
  · exfalso
    have ht : Tendsto (fun w ↦ complexModularJ w - j₀) (𝓝[≠] τ₀) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hJTendsto.mono_left nhdsWithin_le_nhds)
        (hnc.mono fun w hw ↦ sub_ne_zero.mpr hw)
    obtain ⟨τ, h1, h2⟩ := ((ht.eventually h).and hMainBound).exists
    exact h1 h2

end ArithmeticResults
