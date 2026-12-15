/- Reading edition
Uses Minkowski bounds for multiples to characterize nonnegative logarithmically additive
functions on nonzero algebraic integers by their house bounds and integer values.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart2

namespace ArithmeticCore.NumberFields
open NumberField Module NumberField.mixedEmbedding HeightElimination
open scoped nonZeroDivisors

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma minkowskiBound_eq_absNorm_mul (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]

private noncomputable def minkowskiHouseConstant (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1

private lemma one_le_minkowskiHouseConstant : 1 ≤ minkowskiHouseConstant 𝔽 := by
  unfold minkowskiHouseConstant
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]

private lemma one_le_abs_norm_of_ne_zero {x : 𝓞 𝔽} (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this

private lemma exists_multiple_house_le_norm_bound {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (minkowskiHouseConstant 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with hNSpec
  have hN : 1 ≤ N := one_le_abs_norm_of_ne_zero hx
  set M := minkowskiHouseConstant 𝔽
  have hM : 1 ≤ M := one_le_minkowskiHouseConstant
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with htDef2
  have hTNonneg : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [htDef2, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽)) (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, hNSpec]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [minkowskiBound_eq_absNorm_mul, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow hTNonneg, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 = ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ hTNonneg] at this
    exact this.le

private lemma log_additive_pow (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, log_additive_pow χ hmul ha k]
      push_cast
      ring

private lemma integer_log_height_eq_log {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : integerLogHeight q = Real.log |(q : ℝ)| := by
  rw [integerLogHeight, max_eq_right hq]

private lemma log_additive_le_mul_logNorm (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (hEventually34 : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * logHouse a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * logNorm2 a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := one_le_abs_norm_of_ne_zero ha
  set M := minkowskiHouseConstant 𝔽
  have hM : 1 ≤ M := one_le_minkowskiHouseConstant
  have hLogNorm : logNorm2 a = Real.log N / d := by
    rw [logNorm2, integer_log_height_eq_log hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := exists_multiple_house_le_norm_bound (pow_ne_zero k ha)
    have hZNeZero : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) hZNeZero, log_additive_pow χ hmul ha k]
      linarith [(hEventually34 z hZNeZero).1]
    have hNormPow : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [hNormPow] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have hOneLeRpow : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : logHouse y ≤ (Real.log M + k * Real.log N) / d := by
      rw [logHouse]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le hOneLeRpow hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (hEventually34 y hy0).2
    have h4 : c * logHouse y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) = c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [hLogNorm]
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith

theorem log_norm_characterization : LogNormCharacterization := by
  intro 𝔽 _ _ χ c C hc hmul hEventually34 hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have hNNeZero : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := one_le_abs_norm_of_ne_zero ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have hDPos : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hBNeZero : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact hNNeZero hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos hDPos).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ hNNeZero h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha hBNeZero, ← hb, hint n hNNeZero, integer_log_height_eq_log hN]
  have hLogB := log_additive_le_mul_logNorm χ c C hc hmul hEventually34 hBNeZero
  have hLogA := log_additive_le_mul_logNorm χ c C hc hmul hEventually34 ha
  have hlb : logNorm2 b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [logNorm2, hnb, integer_log_height_eq_log (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : logNorm2 a = Real.log |(n : ℝ)| / d := by
    rw [logNorm2, ← hn, integer_log_height_eq_log hN]
  rw [hlb] at hLogB
  rw [hla] at hLogA ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast hDPos
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hLogB
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) = c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm hLogA
  linarith

end ArithmeticCore.NumberFields
