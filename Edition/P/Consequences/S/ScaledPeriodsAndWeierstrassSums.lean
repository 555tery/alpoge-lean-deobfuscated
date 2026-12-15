/- Reading edition
Computes the invariants of scaled periods using normalized Eisenstein series and relates
Weierstrass functions to inverse power sums of orders three and five.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticResults.ThetaRealizationOfModularData.ScaledPeriods

open UpperHalfPlane PeriodPair Filter Topology

noncomputable def scaledPeriodPair (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair where
  ω₁ := 2 * Real.pi * τ / μ
  ω₂ := 2 * Real.pi / μ
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have hc : (2 * Real.pi / μ : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hμ
    have h' : (2 * Real.pi / μ : ℂ) * (s * (τ : ℂ) + t) = 0 := by
      rw [← h]; simp only [Complex.real_smul]; ring
    have h2 := (mul_eq_zero.mp h').resolve_left hc
    have hMapAux4 := congrArg Complex.im h2
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at hMapAux4
    have hs : s = 0 := by
      rcases mul_eq_zero.mp hMapAux4 with hs | hs
      · exact hs
      · exact absurd hs τ.im_pos.ne'
    subst hs
    have hTailBound := congrArg Complex.re h2
    simp at hTailBound
    exact ⟨rfl, hTailBound⟩

private lemma tsum_lattice_eq_tsum_int_pairs (L : PeriodPair) (f : ℂ → ℂ) :
    ∑' l : L.lattice, f l = ∑' v : Fin 2 → ℤ, f (v 0 * L.ω₁ + v 1 * L.ω₂) := by
  let e : (Fin 2 → ℤ) ≃ L.lattice := (finTwoArrowEquiv ℤ).trans L.latticeEquivProd.symm.toEquiv
  rw [← e.tsum_eq]
  congr 1; ext v
  simp [e, L.latticeEquiv_symm_apply]

private lemma scaled_period_G_eq_eisenstein_sum (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) (k : ℕ) :
    (scaledPeriodPair τ μ hμ).G k =
      (μ / (2 * Real.pi)) ^ k * ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v τ := by
  have h := tsum_lattice_eq_tsum_int_pairs (scaledPeriodPair τ μ hμ) (fun x => (x ^ k)⁻¹)
  rw [PeriodPair.G, h, ← tsum_mul_left]
  congr 1; ext v
  simp only [scaledPeriodPair, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
  rw [show (v 0 : ℂ) * (2 * Real.pi * τ / μ) + v 1 * (2 * Real.pi / μ) =
    (2 * Real.pi / μ) * (v 0 * τ + v 1) by ring, mul_pow, mul_inv, div_pow, inv_div, div_pow]

private lemma eisenstein_sum_eq_two_zeta_mul_E (k : ℕ) (hk : 3 ≤ k) (τ : ℍ) :
    ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v τ =
      2 * riemannZeta k * ModularForm.E hk τ := by
  have hE : ModularForm.E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := rfl
  rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ, hE]
  ring

private lemma bernoulli_six2 : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, h5]
  norm_num [Nat.choose]

private lemma riemann_zeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  rw [bernoulli_six2] at h
  norm_num [Nat.factorial] at h
  rw [h]
  ring

theorem scaled_period_g2_eq (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    (scaledPeriodPair τ μ hμ).g₂ = μ ^ 4 * ModularForm.E₄ τ / 12 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [PeriodPair.g₂, scaled_period_G_eq_eisenstein_sum, eisenstein_sum_eq_two_zeta_mul_E 4 (by norm_num)]
  rw [show ((4 : ℕ) : ℂ) = 4 by norm_num, riemannZeta_four]
  field_simp
  ring

theorem scaled_period_g3_eq (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    (scaledPeriodPair τ μ hμ).g₃ = μ ^ 6 * ModularForm.E₆ τ / 216 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [PeriodPair.g₃, scaled_period_G_eq_eisenstein_sum, eisenstein_sum_eq_two_zeta_mul_E 6 (by norm_num)]
  rw [show ((6 : ℕ) : ℂ) = 6 by norm_num, riemann_zeta_six]
  field_simp
  ring

theorem sum_inv_pow_torsion_eq_residue_sum (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) (p k : ℕ) [Fact p.Prime]
    (a : Fin 2 → ZMod p) :
    (scaledPeriodPair τ μ hμ).sumInvPow (2 * Real.pi / μ * (((a 0).val : ℂ) * τ + (a 1).val) / p) k =
      (μ * p / (2 * Real.pi)) ^ k * ∑' v : Fin 2 → ℤ,
        if (fun i => (v i : ZMod p)) = -a then EisensteinSeries.eisSummand k v τ else 0 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set w : (Fin 2 → ℤ) → Fin 2 → ℤ := fun v i => p * v i - (a i).val with hw
  have hwInj : Function.Injective w := by
    intro v v' h
    ext i
    have := congrFun h i
    simp only [hw] at this
    have hp' : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact mul_left_cancel₀ hp' (by linarith)
  have hcast : ∀ v, (fun i => ((w v i : ℤ) : ZMod p)) = -a := by
    intro v; ext i; simp [hw]
  have h := tsum_lattice_eq_tsum_int_pairs (scaledPeriodPair τ μ hμ)
    (fun x => ((x - 2 * Real.pi / μ * (((a 0).val : ℂ) * τ + (a 1).val) / p) ^ k)⁻¹)
  have hsupp : Function.support (fun u : Fin 2 → ℤ =>
      if (fun i => (u i : ZMod p)) = -a then EisensteinSeries.eisSummand k u τ else 0) ⊆
      Set.range w := by
    intro u hu
    have hu' : (fun i => (u i : ZMod p)) = -a := by
      by_contra hNonzero; exact hu (by simp [hNonzero])
    refine ⟨fun i => (u i + (a i).val) / p, ?_⟩
    ext i
    have h1 := congrFun hu' i
    have hdvd : (p : ℤ) ∣ u i + (a i).val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h1, ZMod.natCast_zmod_val]; simp
    simp only [hw]
    rw [Int.mul_ediv_cancel' hdvd]; ring
  rw [PeriodPair.sumInvPow, h, ← hwInj.tsum_eq hsupp, ← tsum_mul_left]
  congr 1; ext v
  simp only [hcast v, ↓reduceIte]
  simp only [scaledPeriodPair, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast, hw]
  push_cast
  rw [show (v 0 : ℂ) * (2 * Real.pi * τ / μ) + v 1 * (2 * Real.pi / μ) -
      2 * Real.pi / μ * (((a 0).val : ℂ) * τ + (a 1).val) / p =
    (2 * Real.pi / (μ * p)) * ((p * v 0 - (a 0).val) * τ + (p * v 1 - (a 1).val)) by
      field_simp; ring, mul_pow, mul_inv, div_pow, inv_div, div_pow]

theorem deriv_weierstrassP_eq_two_mul_sum (L : PeriodPair) (z : ℂ) :
    ℘'[L] z = 2 * L.sumInvPow z 3 := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.sumInvPow, ← tsum_mul_left, ← tsum_neg]
  congr 1; ext l
  rw [show ((l : ℂ) - z) ^ 3 = -((z - l) ^ 3) by ring, inv_neg, div_eq_mul_inv]
  ring

private lemma deriv_weierstrassPDeriv (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice)
    (h : ℘'[L] w ≠ 0) : deriv ℘'[L] w = 6 * ℘[L] w ^ 2 - L.g₂ / 2 := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hd' : DifferentiableAt ℂ ℘'[L] w :=
    (L.differentiableOn_derivWeierstrassP w hw).differentiableAt (hopen.mem_nhds hw)
  have hd : HasDerivAt ℘[L] (℘'[L] w) w := by
    have := ((L.differentiableOn_weierstrassP w hw).differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    simpa using this
  have hF := (hd'.hasDerivAt.fun_pow 2).sub ((((hd.fun_pow 3).const_mul 4).sub (hd.const_mul L.g₂)).sub_const L.g₃)
  have hZeroTerm : (fun x => ℘'[L] x ^ 2 - (4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃)) =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hw] with x hx
    rw [L.derivWeierstrassP_sq x hx]; ring
  have h0 := hF.unique ((hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq hZeroTerm)
  have h1 : ℘'[L] w * (2 * deriv ℘'[L] w - 12 * ℘[L] w ^ 2 + L.g₂) = 0 := by
    push_cast at h0
    linear_combination h0
  have := (mul_eq_zero.mp h1).resolve_left h
  linear_combination this / 2

theorem weierstrassP_mul_sum_three_eq_five (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice)
    (h : ℘'[L] z ≠ 0) : ℘[L] z * L.sumInvPow z 3 = L.sumInvPow z 5 := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hd' : DifferentiableAt ℂ ℘'[L] z :=
    (L.differentiableOn_derivWeierstrassP z hz).differentiableAt (hopen.mem_nhds hz)
  have hd : HasDerivAt ℘[L] (℘'[L] z) z := by
    have := ((L.differentiableOn_weierstrassP z hz).differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    simpa using this
  have hU : ∀ᶠ x in 𝓝 z, x ∉ L.lattice ∧ ℘'[L] x ≠ 0 :=
    (hopen.eventually_mem hz).and (hd'.continuousAt.eventually_ne h)
  have heq : deriv ℘'[L] =ᶠ[𝓝 z] fun x => 6 * ℘[L] x ^ 2 - L.g₂ / 2 :=
    hU.mono fun x hx => deriv_weierstrassPDeriv L hx.1 hx.2
  have h2 : iteratedDeriv 2 ℘'[L] z = 12 * ℘[L] z * ℘'[L] z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq,
      (((hd.fun_pow 2).const_mul 6).sub_const (L.g₂ / 2)).deriv]
    push_cast; ring
  have hTwentyFour : iteratedDeriv 2 ℘'[L] z = 24 * L.sumInvPow z 5 := by
    rw [← L.derivWeierstrassPExcept_of_notMem z hz, L.iteratedDeriv_derivWeierstrassPExcept_self z]
    norm_num [Nat.factorial]
  rw [deriv_weierstrassP_eq_two_mul_sum] at h2
  linear_combination (-1 / 24 : ℂ) * (hTwentyFour.symm.trans h2)

end ArithmeticResults.ThetaRealizationOfModularData.ScaledPeriods
