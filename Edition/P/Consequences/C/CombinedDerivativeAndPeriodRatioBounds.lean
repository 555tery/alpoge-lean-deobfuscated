/- Reading edition
Combines derivative, torsion, regulator and period estimates with divisibility arguments
to bound weighted L-function derivatives and integers supported by the central period
ratio.
-/

module
public import P.Consequences.E.EllipticLSeriesPeriodBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma one_le_log_invariant_size (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (invariantSize (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have hDeltaOne : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : invariantSize (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [invariantSize, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have hPowLe : (864 : ℝ) ≤ invariantSize (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private lemma torsion_card_le (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ ShortCurvePoint A B) (N : ℕ)
    (hN : ∀ s : Finset (ShortCurvePoint A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    rationalTorsionCard W ≤ N := by
  unfold rationalTorsionCard
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private lemma dvd_nat_abs_of_padic_val_le {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (hWitness : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have hkReal : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr hkReal), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := hWitness p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma log_sq_le_rpow2 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma point_count_bounds_of_trace_sq_le {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma prime_dvd_discr_dvd_weighted_radical {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ curveWeightedRadical W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold curveWeightedRadical weightedRadical
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma exists_real_lattice_generator (L : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ L.lattice, ‖z‖ < ε → z = 0 := by
    have hopen : IsOpen ({0} : Set L.lattice) := isOpen_discrete _
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hsub⟩ := hopen 0 rfl
    refine ⟨ε, hε, fun z hz hDistZ => ?_⟩
    have hmem : (⟨z, hz⟩ : L.lattice) ∈ Metric.ball (0 : L.lattice) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      simpa using hDistZ
    have h0 := hsub hmem
    simpa using congrArg Subtype.val h0
  let H : AddSubgroup ℝ := L.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hH : ∀ x : ℝ, x ∈ H ↔ (x : ℂ) ∈ L.lattice := fun x => Iff.rfl
  have hd : Disjoint (H : Set ℝ) (Set.Ioo 0 ε) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨hx0, hxRpow2⟩
    have hx' : (x : ℂ) ∈ L.lattice := (hH x).1 hx
    have h0 := hball _ hx' (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hxRpow2)
    exact hx0.ne' (by exact_mod_cast h0)
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero hε hd
  refine ⟨b, fun x => ?_⟩
  rw [← hH, hb, AddSubgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩

open scoped Classical in
private lemma eventual_derivative_regulator_bound (hIntegralScale : WeierstrassLFunction) (hCoeff : WeierstrassCoefficientBound)
    (hConductorBound2 : weightedRadicalDividesLevel) (hSzpiro : LSeriesDerivativeAtOneBound) (hPeriod6 : PeriodConductorLowerBounds)
    (hMinimal : HeightPreservingShortModelReduction) (hTorsionCard : UniformTorsionCardBound) (hWeight3 : RegulatorInvariantSizeLowerBound) (r k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) : ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), isCompatibleModularCurveData W L f →
      IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ →
      ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤
          K * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
            realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P := by
  obtain ⟨C₁, hC₁⟩ := hSzpiro r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := hPeriod6 (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, hC3⟩ := hWeight3 k
  obtain ⟨N₀, hN₀⟩ := hTorsionCard
  obtain ⟨_, _, hSM⟩ := hMinimal
  have hCSpec9 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hcAux12 : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro K hK W L M f G θ hCurveData hG hθ P hP
  obtain ⟨hΔ, hIntegralMin, -, hM, hf⟩ := hCurveData
  have hE := hIntegralScale W hΔ hIntegralMin
  have hEstimateStep2 := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := hConductorBound2 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ hIntegralMin
  have hT : rationalTorsionCard (W.baseChange ℚ) ≤ N₀ := torsion_card_le _ e N₀ (hN₀ A B hdisc)
  have hOmegaPos := (hC₂ W hΔ hIntegralMin).1
  have hR := hC3 W hΔ hIntegralMin P hP
  have hLogLe58 := one_le_log_invariant_size W hΔ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ curveWeightedRadical W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have hNPos : (0 : ℝ) < curveWeightedRadical W := by linarith
  have hR' : c₃ ≤ heightPairingDet2 (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (invariantSize (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ hLogLe58
    nlinarith
  have hScalarAux3 : c₂ ≤ (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) * realPeriod (W.map (Int.castRingHom ℝ)) := by
    have hsplit : (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) * (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ / 2)) =
        (curveWeightedRadical W : ℝ) ^ (δ / 2) := by
      rw [← rpow_add hNPos]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ (curveWeightedRadical W : ℝ) ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc c₂ ≤ c₂ * (curveWeightedRadical W : ℝ) ^ (δ / 2) := le_mul_of_one_le_right hc₂.le h1
      _ = (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) *
            (c₂ * (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [← hsplit]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hOmegaPos (rpow_nonneg hNPos.le _)
  have hPR : c₂ * c₃ ≤ (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) *
      realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P :=
    mul_le_mul hScalarAux3 hR' hc₃.le (hc₂.le.trans hScalarAux3)
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have hRpowNonneg3 : (M : ℝ) ^ (θ + δ / 2) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have h1 : ‖iteratedDeriv r G 1‖ ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) :=
    hEstimateStep2.trans (mul_le_mul (le_max_left _ _) hRpowNonneg3 (rpow_nonneg (by linarith) _) hCSpec9)
  have h2 : (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hK0 : 0 ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) :=
    div_nonneg (mul_nonneg hCSpec9 (sq_nonneg _)) hcAux12.le
  calc ‖iteratedDeriv r G 1‖ * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hCSpec9 hMp)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃) * (M : ℝ) ^ (θ + δ) := by
        rw [div_mul_cancel₀ _ hcAux12.ne']
        ring
    _ ≤ K * ((curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) * realPeriod (W.map (Int.castRingHom ℝ)) *
          heightPairingDet2 (W.baseChange ℚ) P) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK hPR hcAux12.le (hK0.trans hK)) hMp
    _ = _ := by ring

private lemma eventual_central_period_ratio_bound (hIntegralScale : WeierstrassLFunction) (hCoeff : WeierstrassCoefficientBound)
    (hIter5 : primeTraceReductionBounds) (hConductorBound2 : weightedRadicalDividesLevel) (hPeriodMultiplier : logarithmicPeriodMultiplierBound)
    (hRestrict : CentralValueEichlerPeriodIdentity) (hInvariant : SmallPrimeNotDividingLevel) (hSzpiro : LSeriesDerivativeAtOneBound)
    (hCurveAux : PeriodConductorLowerBounds) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), isCompatibleModularCurveData W L f →
      IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ → ∀ Ω : ℝ,
      (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) →
        (n : ℝ) ≤ K * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨C₁, hC₁⟩ := hPeriodMultiplier
  obtain ⟨C₂, hC₂⟩ := hInvariant
  obtain ⟨C₃, hC3⟩ := hSzpiro 0 (δ / 4) (by positivity)
  obtain ⟨c₄, hc₄, hC4_2⟩ := hCurveAux (δ / 4) (by positivity)
  refine ⟨3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄, ?_⟩
  intro K hK W L M f G θ hW hG hθ Ω hOmegaPos r hr hGOne n hnNonneg hn
  obtain ⟨hΔ, hIntegralMin, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : satisfiesWeierstrassRecurrence W a := hIntegralScale W hΔ hIntegralMin
  have hR : satisfiesDivisorSqrtBound a := hCoeff W a hE
  obtain ⟨c, hc1, hConstBound2, hGenCond⟩ := hC₁ W L M f a hΔ hL hM hE hf
  obtain ⟨l, hLogHeight2, hLogMax, hCastNe⟩ := hC₂ M hM
  have hNM : curveWeightedRadical W ∣ M := hConductorBound2 W M f a hΔ hE hf
  have hNotDvdDelta : ¬ (l : ℤ) ∣ W.Δ := fun h => hLogMax (dvd_trans (prime_dvd_discr_dvd_weighted_radical hLogHeight2 hΔ h) hNM)
  obtain ⟨γ, hγ, hGammaEq3⟩ := hRestrict W M l f a G hM hE hf hG hLogHeight2 hLogMax hNotDvdDelta
  obtain ⟨htPos, hLe2⟩ := point_count_bounds_of_trace_sq_le hLogHeight2.two_le ((hIter5 W l hLogHeight2).1 hNotDvdDelta)
  set t : ℤ := (l : ℤ) + 1 - primeTrace W l with ht
  have hmem := hGenCond γ hγ I
  rw [← hGammaEq3] at hmem
  have hNormProd : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (hOmegaPos _).mp hNormProd
  have hOmegaNonneg : Ω ≠ 0 := by
    rintro rfl
    apply hGOne
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hGOne
    rw [hr]
    simp
  have hCast : (c : ℝ) * t * r = k := mul_right_cancel₀ hOmegaNonneg (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg htPos.le]
  have hMBound2 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hQAux4 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [hMBound2]
      exact hCast
    exact_mod_cast this
  have hdvd := dvd_nat_abs_of_padic_val_le hnNonneg hm0 hr0 hQAux4 hn
  have hkReal : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [hQAux4]; simp)
  have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hkReal) hdvd
    have h2 : (n : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have hGStep : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hAbsPos2 : 0 < |Ω| := abs_pos.mpr hOmegaNonneg
  have app_eval_step_le : (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have hkm2 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← hCast, ← hMBound2, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hAbsOmegaNeZero : |Ω| ≠ 0 := hAbsPos2.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [hGStep, hkm2]
      field_simp
    rw [heq]
    exact hnk
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMBound : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have hMaxOneNonneg : 0 ≤ max C₁ 0 := le_max_right _ _
  have hMaxTwoNonneg : 0 ≤ max C₂ 0 := le_max_right _ _
  have hCThreeNonneg3 : 0 ≤ max C₃ 0 := le_max_right _ _
  have hmb : (m : ℝ) ≤
      3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have hCube2 : (t : ℝ) ≤ 3 * l := by exact_mod_cast hLe2
    have hcBound5 : (c : ℝ) ≤ max C₁ 0 * log (2 * M) :=
      hConstBound2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have hlBound6 : (l : ℝ) ≤ max C₂ 0 * log (2 * M) :=
      hCastNe.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have hClosed4 : (c : ℝ) * l ≤ (max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M)) :=
      mul_le_mul hcBound5 hlBound6 (Nat.cast_nonneg _) (mul_nonneg hMaxOneNonneg hX.le)
    have hLogLe58 := log_sq_le_rpow2 hM1 hδ
    rw [hMBound2]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left hCube2 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M))) := by linarith
      _ = 3 * max C₁ 0 * max C₂ 0 * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left hLogLe58 (by positivity)
  have hCoeffBound2 : ‖G 1‖ ≤ max C₃ 0 * (M : ℝ) ^ (θ + δ / 4) := by
    have := hC3 M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hMBound.le _))
  have hN1 : (1 : ℝ) ≤ curveWeightedRadical W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have hNBound : (0 : ℝ) < curveWeightedRadical W := by linarith
  have hInvOmegaBound : |Ω|⁻¹ ≤ (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
    have hM4 : (Ω : ℂ) ∈ L.lattice := (hOmegaPos Ω).mpr ⟨1, by simp⟩
    have h1 := (hC4_2 W hΔ hIntegralMin).2 L hL (Ω : ℂ) hM4 (Complex.ofReal_ne_zero.mpr hOmegaNonneg)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h4 : 0 < c₄ * (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ / 4)) := by positivity
    calc |Ω|⁻¹ ≤ (c₄ * (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ / 4)))⁻¹ := inv_anti₀ h4 h1
      _ = (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
        rw [rpow_neg hNBound.le]
        field_simp
  have hPowBound8 : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add hMBound]
    congr 1
    ring
  have hK0 : 0 ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ := by
    positivity
  have hpBound : (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) ≤ (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := app_eval_step_le
    _ ≤ (3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (max C₃ 0 * (M : ℝ) ^ (θ + δ / 4)) *
            ((curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) / c₄) := by
        apply mul_le_mul (mul_le_mul hmb hCoeffBound2 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hmb))
          hInvOmegaBound (inv_nonneg.mpr hAbsPos2.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hmb) (le_trans (norm_nonneg _) hCoeffBound2)
    _ = 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ *
          (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [hPowBound8]
        ring
    _ ≤ K * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK hpBound (rpow_nonneg hNBound.le _) (hK0.trans hK)) hMp
          (rpow_nonneg hMBound.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg hNBound.le _))

theorem combine_derivative_and_period_bounds : EllipticLSeriesBoundsReduction := by
  intro hIntegralScale hCoeff hIter5 hConductorBound2 hPeriodMultiplier hRestrict hInvariant hSzpiro hCurveAux hMinimal hTorsionCard hWeight3 r k δ hδ
  obtain ⟨K₁, hK₁⟩ :=
    eventual_derivative_regulator_bound hIntegralScale hCoeff hConductorBound2 hSzpiro hCurveAux hMinimal hTorsionCard hWeight3 r k δ hδ
  obtain ⟨K₂, hK₂⟩ :=
    eventual_central_period_ratio_bound hIntegralScale hCoeff hIter5 hConductorBound2 hPeriodMultiplier hRestrict hInvariant hSzpiro hCurveAux δ hδ
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, ?_⟩
  intro W L M f G θ B hCurveData hG hθ hB
  have hle₁ : K₁ ≤ max 1 (max K₁ K₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hle₂ : K₂ ≤ max 1 (max K₁ K₂) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun P hP => ?_, fun hGOne => ?_⟩
  · rw [hB]
    exact hK₁ _ hle₁ W L M f G θ hCurveData hG hθ P hP
  · obtain ⟨Ω, hOmegaPos⟩ := exists_real_lattice_generator L
    refine ⟨Ω, hOmegaPos, fun s hs n hn hWitness => ?_⟩
    rw [hB]
    exact hK₂ _ hle₂ W L M f G θ hCurveData hG hθ Ω hOmegaPos s hs hGOne n hn hWitness

end ArithmeticResults
