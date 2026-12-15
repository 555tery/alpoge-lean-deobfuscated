/- Reading edition
Combines explicit bounds for torsion-weighted L-function derivatives and integers dividing
the central period ratio using a common constant at exponent δ = 1/(n + 1).
-/

module
public import P.Consequences.E.ExplicitArithmeticCorollaryStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem one_le_log_invariant_size (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem torsion_count_le (W : WeierstrassCurve ℚ) {A B : ℤ}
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

private lemma log_two_mul_sq_le_rpow {M : ℝ} (hM : 1 ≤ M) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hDeltaNonneg : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hn1
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have hinv : 16 / δ ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * ((n : ℝ) + 1) ^ 2 * (2 ^ (δ / 2) * M ^ (δ / 2)) := by rw [hsq, hinv]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * (2 * M ^ (δ / 2)) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by ring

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
private lemma square_bound_by_radical_period_regulator {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ} {s t : ℕ} (hIntegralScale : WeierstrassLFunction)
    (hCoeff : WeierstrassCoefficientBound) (hConductorBound2 : weightedRadicalDividesLevel) (hSzpiro : DerivativeAtOneBound C)
    (hCurveAux : PeriodLowerBound P) (hMinimal : ShortModelHeightComparison s) (hTorsionCard : TorsionCardBound t)
    (hWeight3 : InvariantLogPowerRegulatorBound R) (r k n : ℕ) {δ : ℝ} (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ)
    (hK : (levelDerivativeConstant C P R t r k n : ℝ) ≤ K) (W : WeierstrassCurve ℤ) (L : PeriodPair)
    (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) (hCurveData : isCompatibleModularCurveData W L f)
    (hG : IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G) (hθ : AdmissibleLFunctionExponent f G θ)
    (Q : Fin k → (W.baseChange ℚ).toAffine.Point) (hQ : LinearIndependent ℤ Q) :
    ‖iteratedDeriv r G 1‖ * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤
      K * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
        realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) Q := by
  obtain ⟨hΔ, hMin2, -, hM, hf⟩ := hCurveData
  have hE := hIntegralScale W hΔ hMin2
  have hidx : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = δ / 2 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have hEstimateStep2 := hSzpiro r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  rw [hidx] at hEstimateStep2
  have hdvd := hConductorBound2 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hMinimal W hΔ hMin2
  have hT : rationalTorsionCard (W.baseChange ℚ) ≤ t := torsion_count_le _ e t (hTorsionCard A B hdisc)
  have hOmegaPos := (hCurveAux (2 * n + 1) W hΔ hMin2).1
  rw [hidx] at hOmegaPos
  have hR := hWeight3 k W hΔ hMin2 Q hQ
  have hLogLe58 := one_le_log_invariant_size W hΔ
  have hDeltaNonneg : 0 < δ := by
    rw [hδ]
    positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ curveWeightedRadical W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have hNPos : (0 : ℝ) < curveWeightedRadical W := by linarith
  set Ω := realPeriod (W.map (Int.castRingHom ℝ))
  set ρ := heightPairingDet2 (W.baseChange ℚ) Q
  set N := (curveWeightedRadical W : ℝ)
  have hRhoBound20 : 1 ≤ (R k : ℝ) * ρ := le_trans (one_le_pow₀ hLogLe58) hR
  have hPBound10 : 1 ≤ (P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω) := by
    have hsplit : N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) = N ^ (δ / 2) := by
      rw [← rpow_add hNPos]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ N ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc (1 : ℝ) ≤ N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) := by rw [hsplit]; exact h1
      _ ≤ N ^ (1 / 2 + δ) * ((P (2 * n + 1) : ℝ) * Ω) :=
          mul_le_mul_of_nonneg_left hOmegaPos (rpow_nonneg hNPos.le _)
      _ = _ := by ring
  have hX : 0 < N ^ (1 / 2 + δ) * Ω := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (P (2 * n + 1))) hc
    linarith
  have hρ : 0 < ρ := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (R k)) hc
    linarith
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have h1 : ‖iteratedDeriv r G 1‖ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) :=
    hEstimateStep2.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hM1 (by linarith))
      (Nat.cast_nonneg _))
  have h2 : (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hY : 0 ≤ N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ := by
    have h : N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ =
        N ^ (1 / 2 + δ) * Ω * ρ * (M : ℝ) ^ (θ + δ) := by ring
    rw [h]
    exact mul_nonneg (mul_nonneg hX.le hρ.le) hMp
  calc ‖iteratedDeriv r G 1‖ * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMp)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω)) * ((R k : ℝ) * ρ)) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hPBound10 hRhoBound20)
    _ = (levelDerivativeConstant C P R t r k n : ℝ) *
          (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := by
        unfold levelDerivativeConstant
        push_cast
        ring
    _ ≤ K * (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := mul_le_mul_of_nonneg_right hK hY
    _ = _ := by ring

private lemma divisor_le_weighted_radical_mul_level_pow {m l : ℕ} {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ} (hIntegralScale : WeierstrassLFunction)
    (hCoeff : WeierstrassCoefficientBound) (hIter5 : primeTraceReductionBounds) (hConductorBound2 : weightedRadicalDividesLevel)
    (hPeriodMultiplier : GammaZeroPeriodMultiplierBound m) (hRestrict : CentralValueEichlerPeriodIdentity) (hInvariant : SmallPrimeNonDivisor l)
    (hSzpiro : DerivativeAtOneBound C) (hCurveAux : PeriodLowerBound P) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ) (hK : (centralNumeratorConstant m l C P n : ℝ) ≤ K)
    (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
    (θ : ℝ) (hW : isCompatibleModularCurveData W L f) (hG : IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G)
    (hθ : AdmissibleLFunctionExponent f G θ) (Ω : ℝ) (hOmegaPos : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ j : ℤ, x = j * Ω)
    (r : ℚ) (hr : G 1 = r * Ω) (hGOne : G 1 ≠ 0) (q : ℕ) (hqPos2 : q ≠ 0)
    (hq : ∀ p : ℕ, p.Prime → p ∣ q → (padicValNat p q : ℤ) ≤ padicValRat p r) :
    (q : ℝ) ≤ K * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨hΔ, hMin2, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction
  have hE : satisfiesWeierstrassRecurrence W a := hIntegralScale W hΔ hMin2
  have hR : satisfiesDivisorSqrtBound a := hCoeff W a hE
  obtain ⟨c, hc1, hConstBound2, hGenCond⟩ := hPeriodMultiplier W L M f a hΔ hL hM hE hf
  obtain ⟨p₀, hLogHeight2, hLogMax, hCastNe⟩ := hInvariant M hM
  have hNM : curveWeightedRadical W ∣ M := hConductorBound2 W M f a hΔ hE hf
  have hNotDvdDelta : ¬ (p₀ : ℤ) ∣ W.Δ := fun h =>
    hLogMax (dvd_trans (prime_dvd_discr_dvd_weighted_radical hLogHeight2 hΔ h) hNM)
  obtain ⟨γ, hγ, hGammaEq3⟩ := hRestrict W M p₀ f a G hM hE hf hG hLogHeight2 hLogMax hNotDvdDelta
  obtain ⟨htPos, hLe2⟩ := point_count_bounds_of_trace_sq_le hLogHeight2.two_le ((hIter5 W p₀ hLogHeight2).1 hNotDvdDelta)
  set t : ℤ := (p₀ : ℤ) + 1 - primeTrace W p₀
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
  set u : ℕ := c * t.toNat with hu
  have hut : (u : ℤ) = c * t := by
    rw [hu]
    push_cast
    rw [Int.toNat_of_nonneg htPos.le]
  have huReal : (u : ℝ) = c * t := by exact_mod_cast hut
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hQAux4 : (u : ℚ) * r = k := by
    have : ((u : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [huReal]
      exact hCast
    exact_mod_cast this
  have hdvd := dvd_nat_abs_of_padic_val_le hqPos2 hu0 hr0 hQAux4 hq
  have hkReal : k ≠ 0 := by
    rintro rfl
    have : (u : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hu0) hr0
    exact this (by rw [hQAux4]; simp)
  have hFilter : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hkReal) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have hGStep : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hAbsPos2 : 0 < |Ω| := abs_pos.mpr hOmegaNonneg
  have hQUpper8 : (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := by
    have hku : |(k : ℝ)| = u * |(r : ℝ)| := by
      rw [← hCast, ← huReal, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hAbsOmegaNeZero : |Ω| ≠ 0 := hAbsPos2.ne'
    have heq : (u : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [hGStep, hku]
      field_simp
    rw [heq]
    exact hFilter
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMBound : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have hDeltaNonneg : 0 < δ := by
    rw [hδ]
    positivity
  have hidx : 1 / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have hUpperBound7 : (u : ℝ) ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have hCube2 : (t : ℝ) ≤ 3 * p₀ := by exact_mod_cast hLe2
    have hClosed4 : (c : ℝ) * p₀ ≤ (m * log (2 * M)) * (l * log (2 * M)) :=
      mul_le_mul hConstBound2 hCastNe (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hX.le)
    have hLogLe58 := log_two_mul_sq_le_rpow hM1 n hδ
    rw [huReal]
    calc (c : ℝ) * t ≤ c * (3 * p₀) := mul_le_mul_of_nonneg_left hCube2 (Nat.cast_nonneg _)
      _ = 3 * (c * p₀) := by ring
      _ ≤ 3 * ((m * log (2 * M)) * (l * log (2 * M))) := by linarith
      _ = 3 * m * l * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left hLogLe58 (by positivity)
  have hCoeffBound2 : ‖G 1‖ ≤ (C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4) := by
    have := hSzpiro 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero, hidx] at this
    exact this
  have hN1 : (1 : ℝ) ≤ curveWeightedRadical W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have hNBound : (0 : ℝ) < curveWeightedRadical W := by linarith
  have hInvOmegaBound : |Ω|⁻¹ ≤ (P (4 * n + 3) : ℝ) * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) := by
    have hM4 : (Ω : ℂ) ∈ L.lattice := (hOmegaPos Ω).mpr ⟨1, by simp⟩
    have h1 := (hCurveAux (4 * n + 3) W hΔ hMin2).2 L hL (Ω : ℂ) hM4 (Complex.ofReal_ne_zero.mpr hOmegaNonneg)
    rw [hidx, Complex.norm_real, Real.norm_eq_abs] at h1
    have hBase4 : 1 ≤ (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|) := by
      have h2 : (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) *
          (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
        rw [← rpow_add hNBound]
        simp
      calc (1 : ℝ) = (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) *
            (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ / 4)) := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hNBound.le _)
    calc |Ω|⁻¹ = |Ω|⁻¹ * 1 := (mul_one _).symm
      _ ≤ |Ω|⁻¹ * ((curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|)) :=
          mul_le_mul_of_nonneg_left hBase4 (inv_nonneg.mpr hAbsPos2.le)
      _ = (P (4 * n + 3) : ℝ) * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) := by
          field_simp
  have hPowBound8 : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add hMBound]
    congr 1
    ring
  have hK0 : 0 ≤ (centralNumeratorConstant m l C P n : ℝ) := Nat.cast_nonneg _
  have hpBound : (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) ≤ (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := hQUpper8
    _ ≤ (3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4)) *
            ((P (4 * n + 3) : ℝ) * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul hUpperBound7 hCoeffBound2 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hUpperBound7))
          hInvOmegaBound (inv_nonneg.mpr hAbsPos2.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hUpperBound7) (le_trans (norm_nonneg _) hCoeffBound2)
    _ = (centralNumeratorConstant m l C P n : ℝ) * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ / 4) *
          (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [hPowBound8]
        unfold centralNumeratorConstant
        push_cast
        ring
    _ ≤ K * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK hpBound (rpow_nonneg hNBound.le _) (hK0.trans hK)) hMp
          (rpow_nonneg hMBound.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg hNBound.le _))

theorem combine_explicit_l_function_bounds : MixedRadicalLevelBoundsFromInputs := by
  intro m l C P R s t hIntegralScale hCoeff hIter5 hConductorBound2 hPeriodMultiplier hRestrict hInvariant hSzpiro hCurveAux hMinimal hTorsionCard hWeight3
    r k n W L M f G θ B hCurveData hG hθ hB
  have hA : (levelDerivativeConstant C P R t r k n : ℝ) ≤ (mixedRadicalLevelConstant m l C P R t r k n : ℝ) := by
    have h : levelDerivativeConstant C P R t r k n ≤ mixedRadicalLevelConstant m l C P R t r k n := by
      unfold mixedRadicalLevelConstant
      omega
    exact_mod_cast h
  have hSumMul : (centralNumeratorConstant m l C P n : ℝ) ≤ (mixedRadicalLevelConstant m l C P R t r k n : ℝ) := by
    have h : centralNumeratorConstant m l C P n ≤ mixedRadicalLevelConstant m l C P R t r k n := by
      unfold mixedRadicalLevelConstant
      omega
    exact_mod_cast h
  refine ⟨fun Q hQ => ?_, fun hGOne => ?_⟩
  · rw [hB]
    exact square_bound_by_radical_period_regulator hIntegralScale hCoeff hConductorBound2 hSzpiro hCurveAux hMinimal hTorsionCard hWeight3 r k n rfl _ hA
      W L M f G θ hCurveData hG hθ Q hQ
  · obtain ⟨Ω, hOmegaPos⟩ := exists_real_lattice_generator L
    refine ⟨Ω, hOmegaPos, fun q hq j hj hWitness => ?_⟩
    rw [hB]
    exact divisor_le_weighted_radical_mul_level_pow hIntegralScale hCoeff hIter5 hConductorBound2 hPeriodMultiplier hRestrict hInvariant hSzpiro hCurveAux n rfl _ hSumMul
      W L M f G θ hCurveData hG hθ Ω hOmegaPos q hq hGOne j hj hWitness

end ArithmeticResults
