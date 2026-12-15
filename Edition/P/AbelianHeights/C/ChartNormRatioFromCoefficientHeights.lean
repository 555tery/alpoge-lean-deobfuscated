/- Reading edition
Derives a chart norm ratio bound from minimal polynomial coefficient heights using number
field norm estimates and bounds on signed exponents.
-/

module
public import P.AbelianHeights.S.ScaledConeChartArithmeticConditions
public import P.Roth.H.HeightUnderExtensionsAndAutomorphisms

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module Polynomial

private lemma log_height_one_pair_eq {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]

private lemma log_height_one_algebra_map2 {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have thetaLevel : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← thetaLevel, ArithmeticCore.Roth2.Subspace2.mul_height_algebra_map2, Real.log_pow]

private lemma log_abs_norm_le_log_height {K : Type} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) : Real.log |(Algebra.norm ℚ x : ℝ)| ≤ logHeight₁ x := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, NumberField.logHeight₁_eq,
    Real.log_prod (fun w _ => pow_ne_zero _ ((_root_.map_ne_zero _).mpr hx))]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun w _ => ?_) hfin
  rw [Real.log_pow, Real.posLog_apply]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

private lemma logHeight_intCast {m : ℤ} (hm : m ≠ 0) :
    logHeight₁ (m : ℚ) = Real.log |(m : ℝ)| := by
  rw [Rat.logHeight₁_eq_log_max]
  have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  simp only [Rat.num_intCast, Rat.den_intCast, max_eq_left h1]
  rw [Nat.cast_natAbs, Int.cast_abs]

private lemma log_height_norm_le {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight₁ (Algebra.norm ℚ x) ≤ (2 * finrank ℚ K + 1) * logHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [logHeight₁_zero]
  obtain ⟨n, hn, hnle, hint⟩ := exists_nat_le_mulHeight₁ x
  have : NeZero n := ⟨hn⟩
  set N := finrank ℚ K
  set q := Algebra.norm ℚ x with hqDef2
  have hq : q ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  let integralMultiple : 𝓞 K := ⟨(n : K) * x, hint⟩
  set m := Algebra.norm ℤ integralMultiple
  have hm : (m : ℚ) = (n : ℚ) ^ N * q := by
    have h1 : ((Algebra.norm ℤ integralMultiple : ℤ) : ℚ) = Algebra.norm ℚ ((n : K) * x) :=
      Algebra.coe_norm_int integralMultiple
    rw [h1, map_mul, show (n : K) = algebraMap ℚ K (n : ℚ) by simp, Algebra.norm_algebraMap]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm
    exact hq ((mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hn)))
  have hsplit : q = ((n : ℚ) ^ N)⁻¹ * (m : ℚ) := by
    rw [hm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hn)), one_mul]
  have hMBound2 : |(m : ℝ)| = (n : ℝ) ^ N * |(q : ℝ)| := by
    have : (m : ℝ) = (n : ℝ) ^ N * (q : ℝ) := by exact_mod_cast hm
    rw [this, abs_mul, abs_of_pos (pow_pos hnpos _)]
  have hQPos3 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hLogM : Real.log |(m : ℝ)| = N * Real.log n + Real.log |(q : ℝ)| := by
    rw [hMBound2, Real.log_mul (pow_ne_zero _ hnpos.ne') (abs_ne_zero.mpr hQPos3), Real.log_pow]
  have hLogLeHeight : Real.log n ≤ logHeight₁ x :=
    Real.log_le_log hnpos hnle
  have hq' : Real.log |(q : ℝ)| ≤ logHeight₁ x := log_abs_norm_le_log_height hx
  have h0 : 0 ≤ logHeight₁ x := zero_le_logHeight₁ x
  calc logHeight₁ q ≤ logHeight₁ (((n : ℚ) ^ N)⁻¹) + logHeight₁ (m : ℚ) := by
        rw [hsplit]; exact logHeight₁_mul_le _ _
    _ = N * Real.log n + (N * Real.log n + Real.log |(q : ℝ)|) := by
        rw [logHeight₁_inv, logHeight₁_pow, Rat.logHeight₁_natCast, logHeight_intCast hm0, hLogM]
    _ ≤ (2 * N + 1) * logHeight₁ x := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hLogLeHeight hN]

private def minpolyDerivativeHeightFactor (d : ℕ) (C : ℝ) : ℝ :=
  (d + 1) * (d * (C + Real.log (d + 1)) + d) + d * Real.log (d + 1)

private lemma log_height_aeval_minpoly_derivative_le {K : Type} [Field K] [NumberField K] {d : ℕ}
    (hd : finrank ℚ K ≤ d) {C : ℝ} (hC : 0 ≤ C) (θ : K)
    (hcoeff : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ C * (logHeight₁ θ + 1)) :
    logHeight₁ (aeval θ (derivative (minpoly ℚ θ))) ≤
      minpolyDerivativeHeightFactor d C * (logHeight₁ θ + 1) := by
  set p := minpoly ℚ θ
  set h := logHeight₁ θ
  have h0 : 0 ≤ h := zero_le_logHeight₁ θ
  have hdeg : p.natDegree ≤ d := (minpoly.natDegree_le θ).trans hd
  have hDegBound : p.derivative.natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
  set s := Finset.range (p.derivative.natDegree + 1)
  have hs : s.card ≤ d + 1 := by simp only [s, Finset.card_range]; omega
  have hs1 : 1 ≤ s.card := by simp [s]
  have hLogNonneg65 : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
  have hLogSumBound : Real.log s.card ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hs1) (by exact_mod_cast hs)
  have hdR : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast hd
  have hPointwise : ∀ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
    intro k hk
    have hk' : k ≤ d := by simp only [s, Finset.mem_range] at hk; omega
    have hCast : (k : ℝ) ≤ d := by exact_mod_cast hk'
    have hc : logHeight₁ (p.derivative.coeff k) ≤ C * (h + 1) + Real.log (d + 1) := by
      rw [coeff_derivative]
      have hEstimate20 : logHeight₁ ((k : ℚ) + 1) = Real.log ((k : ℝ) + 1) := by
        have := Rat.logHeight₁_natCast (k + 1)
        push_cast at this
        exact this
      calc logHeight₁ (p.coeff (k + 1) * ((k : ℚ) + 1))
          ≤ logHeight₁ (p.coeff (k + 1)) + logHeight₁ ((k : ℚ) + 1) := logHeight₁_mul_le _ _
        _ ≤ C * (h + 1) + Real.log (d + 1) := by
          rw [hEstimate20]
          gcongr
          exact hcoeff _
    have hc0 : 0 ≤ logHeight₁ (p.derivative.coeff k) := zero_le_logHeight₁ _
    rw [Algebra.smul_def]
    calc logHeight₁ (algebraMap ℚ K (p.derivative.coeff k) * θ ^ k)
        ≤ logHeight₁ (algebraMap ℚ K (p.derivative.coeff k)) + logHeight₁ (θ ^ k) :=
          logHeight₁_mul_le _ _
      _ = finrank ℚ K * logHeight₁ (p.derivative.coeff k) + k * h := by
          rw [log_height_one_algebra_map2, logHeight₁_pow]
      _ ≤ d * (C * (h + 1) + Real.log (d + 1)) + d * h := by
          gcongr
      _ ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
          have hdNonneg : (0 : ℝ) ≤ d := d.cast_nonneg
          nlinarith [mul_nonneg hdNonneg hLogNonneg65, mul_nonneg (mul_nonneg hdNonneg hLogNonneg65) h0]
  have hsum : ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      s.card * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
    have := Finset.sum_le_card_nsmul s _ _ hPointwise
    simpa [nsmul_eq_mul] using this
  have hB0 : 0 ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by positivity
  calc logHeight₁ (aeval θ p.derivative)
      = logHeight₁ (∑ k ∈ s, p.derivative.coeff k • θ ^ k) := by rw [aeval_eq_sum_range]
    _ ≤ totalWeight K * Real.log s.card + ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) :=
        logHeight₁_sum_le _ _
    _ ≤ d * Real.log (d + 1) + (d + 1) * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
        rw [totalWeight_eq_finrank]
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB0)
    _ ≤ minpolyDerivativeHeightFactor d C * (h + 1) := by
        unfold minpolyDerivativeHeightFactor
        have hdNonneg : (0 : ℝ) ≤ d := d.cast_nonneg
        nlinarith [mul_nonneg (mul_nonneg hdNonneg hLogNonneg65) h0]

private lemma log_height_le_of_normalized_bound {F : Type} [Field F] [NumberField F] {x : F} {Q : ℝ}
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ Q) : logHeight₁ x ≤ finrank ℚ F * Q := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [log_height_one_pair_eq, div_le_iff₀ hF] at hx
  linarith

private lemma tower_finrank_bounds (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] :
    finrank ℚ L ≤ finrank ℚ L' ∧ finrank L L' ≤ finrank ℚ L' := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hFinrankPos2 : 0 < finrank ℚ L := Module.finrank_pos
  have hrPos : 0 < finrank L L' := Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ L L']
  exact ⟨Nat.le_mul_of_pos_right _ hrPos, Nat.le_mul_of_pos_left _ hFinrankPos2⟩

private lemma relative_degree_mul_log_height_le {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    (finrank L L' : ℝ) * logHeight₁ x ≤ d * Q := by
  have hFinrankMul : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  calc (finrank L L' : ℝ) * logHeight₁ x ≤ finrank L L' * (finrank ℚ L * Q) := by
        gcongr; exact log_height_le_of_normalized_bound hx
    _ = finrank ℚ L' * Q := by rw [← hFinrankMul]; ring
    _ ≤ d * Q := by gcongr

private lemma derivative_norm_power_ne_zero_height {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {g a d : ℕ} {C Q : ℝ} (hd : finrank ℚ L' ≤ d)
    (hQ : 0 ≤ Q) (E : AuxiliaryPointData 𝒞 L L') {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hE : E.isValidScaledChart g t y)
    (hHeightLe44 : logHeight ![(1 : L), E.primElt] / finrank ℚ L ≤ Q)
    (hG : logHeight ![(1 : L'), E.G] / finrank ℚ L' ≤ Q)
    (hcoeff : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ E.primElt).coeff k] ≤
      C * (logHeight ![(1 : L), E.primElt] + 1)) :
    E.derivativeScaleNormPower g a ≠ 0 ∧ logHeight₁ (E.derivativeScaleNormPower g a) ≤
      g * a * ((2 * d + 1) *
        (minpolyDerivativeHeightFactor d (max C 0) * d * (Q + 1) + d * Q)) := by
  set B := minpolyDerivativeHeightFactor d (max C 0)
  obtain ⟨hFinrankLe11, hrd⟩ := tower_finrank_bounds L L'
  have hB0 : 0 ≤ B := by
    have := le_max_right C 0
    have hLogNonneg65 : 0 ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    simp only [B, minpolyDerivativeHeightFactor]
    positivity
  have hCoeffEq5 : ∀ k, logHeight₁ ((minpoly ℚ E.primElt).coeff k) ≤
      max C 0 * (logHeight₁ E.primElt + 1) := by
    intro k
    have h1 := hcoeff k
    rw [log_height_one_pair_eq, log_height_one_pair_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [zero_le_logHeight₁ E.primElt]))
  have hc := log_height_aeval_minpoly_derivative_le (hFinrankLe11.trans hd) (le_max_right _ _) E.primElt hCoeffEq5
  set c := aeval E.primElt (derivative (minpoly ℚ E.primElt)) with hcEq
  have hc0 : c ≠ 0 := (Algebra.IsSeparable.isSeparable ℚ E.primElt).aeval_derivative_ne_zero
    (minpoly.aeval ℚ E.primElt)
  have hProd3 : algebraMap L L' c * E.G ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hc0) hE.2.2.2.1
  refine ⟨pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr hProd3), ?_⟩
  unfold AuxiliaryPointData.derivativeScaleNormPower
  rw [← hcEq, logHeight₁_pow]
  have hnorm := log_height_norm_le (algebraMap L L' c * E.G)
  have hmul := logHeight₁_mul_le (algebraMap L L' c) E.G
  rw [log_height_one_algebra_map2] at hmul
  have hFinrankMul : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  have hRelDegreeLe : (finrank L L' : ℝ) ≤ d := by exact_mod_cast hrd.trans hd
  have hProdAux2 := log_height_le_of_normalized_bound hHeightLe44
  have hrc : (finrank L L' : ℝ) * logHeight₁ c ≤ B * d * (Q + 1) := by
    calc (finrank L L' : ℝ) * logHeight₁ c
        ≤ finrank L L' * (B * (finrank ℚ L * Q + 1)) := by
          gcongr
          exact hc.trans (by gcongr)
      _ = B * (finrank ℚ L' * Q + finrank L L') := by rw [← hFinrankMul]; ring
      _ ≤ B * (d * Q + d) := by gcongr
      _ = B * d * (Q + 1) := by ring
  have hG2 : logHeight₁ E.G ≤ d * Q := (log_height_le_of_normalized_bound hG).trans (by gcongr)
  have hinner : logHeight₁ (algebraMap L L' c * E.G) ≤ B * d * (Q + 1) + d * Q := by linarith
  have hAbsNormLe2 : logHeight₁ (Algebra.norm ℚ (algebraMap L L' c * E.G)) ≤
      (2 * d + 1) * (B * d * (Q + 1) + d * Q) :=
    hnorm.trans (mul_le_mul (by linarith) hinner (zero_le_logHeight₁ _) (by positivity))
  push_cast
  exact mul_le_mul_of_nonneg_left hAbsNormLe2 (by positivity)

private lemma norm_algebraMap_ne_zero_height {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx0 : x ≠ 0) (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    Algebra.norm ℚ (algebraMap L L' x) ≠ 0 ∧
      logHeight₁ (Algebra.norm ℚ (algebraMap L L' x)) ≤ (2 * d + 1) * (d * Q) := by
  refine ⟨Algebra.norm_ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr hx0), ?_⟩
  have h1 := log_height_norm_le (algebraMap L L' x)
  rw [log_height_one_algebra_map2] at h1
  have h3 := relative_degree_mul_log_height_le hd hQ hx
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  exact h1.trans (mul_le_mul (by linarith) h3 (by positivity) (by positivity))

private lemma signed_exponent_parts_le {w : ℤ} {a e g k : ℕ} (hw : w = a * ((e : ℤ) - g * k) + 1) :
    (((-w).toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 ∧ ((w.toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 := by
  have h1 : (0 : ℤ) ≤ a * (g * k) := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  have hu : (((-w).toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  have hWitness : ((w.toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  exact ⟨by exact_mod_cast hu, by exact_mod_cast hWitness⟩

private lemma combine_chart_ratio_height_bounds {a a' g e k d B Q T errBound3 u v : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hg : 0 ≤ g) (he : 0 ≤ e) (hk : 0 ≤ k) (hQ : 0 ≤ Q)
    (hSizeNonneg2 : 0 ≤ T) (hT : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1)) (hWNonneg25 : 0 ≤ errBound3)
    (hWLe19 : errBound3 ≤ (2 * d + 1) * d * (Q + 1)) (hu : u ≤ a * (e + g * k) + 1)
    (hWitness : v ≤ a * (e + g * k) + 1) :
    (a' * Q + g * a * T + u * errBound3) + (a' * Q + g * a * T + v * errBound3) ≤
      (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
        ((a + a' + 1) * (Q + 1)) := by
  set S := a + a' + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  have htLower : a' * Q ≤ S * (Q + 1) :=
    mul_le_mul (by linarith) (by linarith) hQ hS0
  have hSq : g * a * T ≤ g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1)) := by
    calc g * a * T ≤ g * S * ((2 * d + 1) * (B * d + d) * (Q + 1)) := by
          gcongr; linarith
      _ = _ := by ring
  have hW : a * (e + g * k) + 1 ≤ (e + g * k + 1) * S := by
    rw [hS]; nlinarith [mul_nonneg ha' (add_nonneg he (mul_nonneg hg hk))]
  have hu' : u ≤ (e + g * k + 1) * S := hu.trans hW
  have hv' : v ≤ (e + g * k + 1) * S := hWitness.trans hW
  have hu0 : u * errBound3 ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hu' hWLe19 hWNonneg25 (by positivity)
  have hNz2 : v * errBound3 ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hv' hWLe19 hWNonneg25 (by positivity)
  have : (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
      (S * (Q + 1)) = 2 * (S * (Q + 1)) + 2 * (g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1))) +
      2 * ((e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1))) := by ring
  rw [this]
  linarith

theorem norm_ratio_bound_from_heights : NormRatioBoundFromHeights := by
  intro hCAux4 𝒞 g e d K C₀ a₀ α
  obtain ⟨complementDigitSum, hCProp⟩ := hCAux4 d
  refine ⟨(2 + 2 * g * ((2 * d + 1) * (minpolyDerivativeHeightFactor d (max complementDigitSum 0) * d + d)) +
    2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d))) * (max C₀ 0 + 1), ?_⟩
  intro a a' L L' _ _ _ _ _ t y D replicatedSquareIndex n floorJPower hGood hV hSumAux2 hHeightLe44 hProdAux6 hG hGAux3 hLamBound hn hnS hLogLeHeight hLogFloor
  have hd : finrank ℚ L' ≤ d := hGood.1
  have hFinrankLe11 : finrank ℚ L ≤ d := (tower_finrank_bounds L L').1.trans hd
  have hdNonneg : (0 : ℝ) ≤ d := d.cast_nonneg
  have hIndexJ : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hQNonneg : 0 ≤ C₀ * (normalizedLogHeight3 t + 1) := le_trans (div_nonneg (logHeight_nonneg _) hDegPos.le) hHeightLe44
  obtain ⟨hP0, hPSpec⟩ := derivative_norm_power_ne_zero_height (a := a) hd hQNonneg D hV hHeightLe44 hG
    ((hCProp L hFinrankLe11 D.primElt hV.2.1).1)
  obtain ⟨hEstimateLeft, hEstimateRight2⟩ := derivative_norm_power_ne_zero_height (a := a) hd hQNonneg replicatedSquareIndex hSumAux2 hProdAux6 hGAux3
    ((hCProp L hFinrankLe11 replicatedSquareIndex.primElt hSumAux2.2.1).1)
  obtain ⟨hLambdaNonneg, hΛ⟩ := norm_algebraMap_ne_zero_height (L' := L') hd hQNonneg
    (div_ne_zero hSumAux2.2.2.1 hV.2.2.1) hLamBound
  obtain ⟨hu, hWitness⟩ := signed_exponent_parts_le (w := normExponent2 (𝒞 := 𝒞) g e a) (k := 𝒞.k₁) rfl
  have hnLog : logHeight₁ (n : ℚ) ≤ C₀ * (normalizedLogHeight3 t + 1) := by
    rw [logHeight_intCast hn.ne', abs_of_pos (by exact_mod_cast hn)]; exact hLogLeHeight
  have hFloorHeight : logHeight₁ (floorJPower : ℚ) ≤ C₀ * (normalizedLogHeight3 t + 1) := by
    rw [logHeight_intCast hnS.ne', abs_of_pos (by exact_mod_cast hnS)]; exact hLogFloor
  generalize hB : minpolyDerivativeHeightFactor d (max complementDigitSum 0) = B at hPSpec hEstimateRight2 ⊢
  have hB0 : 0 ≤ B := by
    rw [← hB]
    have := le_max_right complementDigitSum 0
    have hLogNonneg65 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
    unfold minpolyDerivativeHeightFactor
    positivity
  generalize hQ : C₀ * (normalizedLogHeight3 t + 1) = Q at hQNonneg hPSpec hEstimateRight2 hΛ hnLog hFloorHeight
  generalize hNorm14 : Algebra.norm ℚ (algebraMap L L' (replicatedSquareIndex.s / D.s)) = Λ at hLambdaNonneg hΛ
  have hLiftEq : chartNormRatio D replicatedSquareIndex n floorJPower g e a a' =
      (n : ℚ) ^ a' * D.derivativeScaleNormPower g a * Λ ^ (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat /
        ((floorJPower : ℚ) ^ a' * replicatedSquareIndex.derivativeScaleNormPower g a * Λ ^ (normExponent2 (𝒞 := 𝒞) g e a).toNat) := by
    rw [← hNorm14]; rfl
  generalize D.derivativeScaleNormPower g a = P at hP0 hPSpec hLiftEq
  generalize replicatedSquareIndex.derivativeScaleNormPower g a = denFactor2 at hEstimateLeft hEstimateRight2 hLiftEq
  generalize (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat = u at hu hLiftEq
  generalize (normExponent2 (𝒞 := 𝒞) g e a).toNat = v at hWitness hLiftEq
  rw [hLiftEq]
  have hnNonneg : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hFloorNe : (floorJPower : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hnNonneg) hP0) (pow_ne_zero _ hLambdaNonneg))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hFloorNe) hEstimateLeft) (pow_ne_zero _ hLambdaNonneg)), ?_⟩
  set T : ℝ := (2 * d + 1) * (B * d * (Q + 1) + d * Q) with hT
  set errBound3 : ℝ := (2 * d + 1) * (d * Q) with hWLe19
  have hSlice : ∀ (m : ℤ) (R : ℚ) (j : ℕ), logHeight₁ (m : ℚ) ≤ Q → logHeight₁ R ≤ g * a * T →
      logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j) ≤ a' * Q + g * a * T + j * errBound3 := by
    intro m R j hm hR
    calc logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j)
        ≤ logHeight₁ ((m : ℚ) ^ a' * R) + logHeight₁ (Λ ^ j) := logHeight₁_mul_le _ _
      _ ≤ logHeight₁ ((m : ℚ) ^ a') + logHeight₁ R + logHeight₁ (Λ ^ j) := by
          gcongr; exact logHeight₁_mul_le _ _
      _ = a' * logHeight₁ (m : ℚ) + logHeight₁ R + j * logHeight₁ Λ := by
          rw [logHeight₁_pow, logHeight₁_pow]
      _ ≤ a' * Q + g * a * T + j * errBound3 := by gcongr
  have hnum := hSlice n P u hnLog hPSpec
  have hden := hSlice floorJPower denFactor2 v hFloorHeight hEstimateRight2
  have hSizeNonneg2 : 0 ≤ T := by positivity
  have hBoundAux4 : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1) := by
    have h1 : (d : ℝ) * Q ≤ d * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) hdNonneg
    have : B * d * (Q + 1) + d * Q ≤ (B * d + d) * (Q + 1) := by
      calc B * d * (Q + 1) + d * Q ≤ B * d * (Q + 1) + d * (Q + 1) := by linarith only [h1]
        _ = _ := by ring
    calc T ≤ (2 * d + 1) * ((B * d + d) * (Q + 1)) := by rw [hT]; gcongr
      _ = _ := by ring
  have hLabelBound2 : errBound3 ≤ (2 * d + 1) * d * (Q + 1) := by
    calc errBound3 ≤ (2 * d + 1) * (d * (Q + 1)) := by rw [hWLe19]; gcongr; linarith
      _ = _ := by ring
  have hSubEq := combine_chart_ratio_height_bounds (a := a) (a' := a') (g := g) (e := e) (k := 𝒞.k₁) (d := d)
    (u := u) (v := v) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hQNonneg hSizeNonneg2 hBoundAux4 (by positivity) hLabelBound2 hu hWitness
  have hQLower : Q + 1 ≤ (max C₀ 0 + 1) * (normalizedLogHeight3 t + 1) := by
    have : C₀ * (normalizedLogHeight3 t + 1) ≤ max C₀ 0 * (normalizedLogHeight3 t + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have hM1 : 1 ≤ normalizedLogHeight3 t + 1 := by linarith
    rw [← hQ]
    linarith only [this, hM1]
  have hKappaPos : 0 ≤ 2 + 2 * (g : ℝ) * ((2 * d + 1) * (B * d + d)) +
      2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d)) := by positivity
  rw [div_eq_mul_inv]
  calc _ ≤ logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) +
        logHeight₁ (((floorJPower : ℚ) ^ a' * denFactor2 * Λ ^ v)⁻¹) := logHeight₁_mul_le _ _
    _ = logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) + logHeight₁ ((floorJPower : ℚ) ^ a' * denFactor2 * Λ ^ v) := by
        rw [logHeight₁_inv]
    _ ≤ (a' * Q + g * a * T + u * errBound3) + (a' * Q + g * a * T + v * errBound3) := add_le_add hnum hden
    _ ≤ _ := hSubEq
    _ ≤ _ := by
        have h2 : ((a : ℝ) + a' + 1) * (Q + 1) ≤
            (a + a' + 1) * ((max C₀ 0 + 1) * (normalizedLogHeight3 t + 1)) :=
          mul_le_mul_of_nonneg_left hQLower (by positivity)
        calc _ ≤ _ * ((a + a' + 1) * ((max C₀ 0 + 1) * (normalizedLogHeight3 t + 1))) :=
              mul_le_mul_of_nonneg_left h2 hKappaPos
          _ = _ := by ring

end ArithmeticCore.AbelianHeights2
