/- Reading edition
Shows that for sufficiently small positive ε, points admitting the specified simultaneous
fractional ideal approximations occupy less than half the volume of a fundamental domain.
-/

import P.NumberFields.S.SublatticeCovolumeCounting
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace ArithmeticCore.NumberFields

variable {F : Type*} [Field F] [NumberField F]

def fractionalIdealApproximationSet (I : FractionalIdeal (𝓞 F)⁰ F) (ε : ℝ) : Set (mixedSpace F) :=
  {x | ∃ a ∈ I, a ≠ 0 ∧ ∃ b ∈ I, ∀ w : InfinitePlace F, (6 * max (ε * w a)
    (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F <
      √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)}

private theorem mem_ball_iff_norm_at_place_lt {y : mixedSpace F} {r : ℝ} :
    y ∈ Metric.ball (0 : mixedSpace F) r ↔ ∀ w : InfinitePlace F, normAtPlace w y < r := by
  rw [mem_ball_zero_iff, norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff]
  simp

private theorem volume_mixed_space_ball {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : mixedSpace F) r) =
      convexBodyLTFactor F * ENNReal.ofReal r ^ finrank ℚ F := by
  rw [← Real.coe_toNNReal _ hr.le, ← convexBodyLT_const_eq_ball (by simpa using hr),
    convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
    ENNReal.ofReal_coe_nnreal]

theorem approximation_volume_lt_half {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      2 * volume (fractionalIdealApproximationSet I ε ∩ fundamentalDomain (latticeBasis F)) <
        volume (fundamentalDomain (latticeBasis F)) := by
  set d := finrank ℚ F with hdDef
  have hd : 0 < d := finrank_pos
  set N : ℝ := ((FractionalIdeal.absNorm I : ℚ) : ℝ) with hNDef5
  have hN : 0 < N := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 :=
        fun h => hI (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    have := lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
    exact Rat.cast_pos.mpr this
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  set K : ℝ := √|(discr F : ℝ)| * N with hKDef7
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr hdisc) hN
  set ρ : ℝ := K ^ ((d : ℝ)⁻¹) / 6 with hRhoDef2
  have hρ : 0 < ρ := by positivity
  have hSixRhoPow : (6 * ρ) ^ d = K := by
    rw [hRhoDef2, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), ← Real.rpow_natCast,
      ← Real.rpow_mul hK.le, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨R₀, hR₀⟩ := eventually_ideal_point_count_le hI
  have hM : (0 : ℝ) < max R₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨ρ / max R₀ 1, div_pos hρ hM, fun ε hε hEpsSmall => ?_⟩
  set R : ℝ := ρ / ε with hRDef2
  have hRPos : 0 < R := div_pos hρ hε
  have hR : R ≥ R₀ := by
    have h1 : ε * max R₀ 1 ≤ ρ := (le_div_iff₀ hM).mp hEpsSmall
    have h2 : max R₀ 1 ≤ R := (le_div_iff₀ hε).mpr (by linarith [mul_comm ε (max R₀ 1)])
    exact (le_max_left _ _).trans h2
  obtain ⟨hfin, hCard⟩ := hR₀ R hR
  set A := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R} with hADef2
  have hEpsRhoPos : 0 < ε * ρ := mul_pos hε hρ
  set B := Metric.ball (0 : mixedSpace F) (ε * ρ) with hBDef4
  set fundDomain := fundamentalDomain (latticeBasis F) with hDomainDef
  set T := hfin.toFinset.erase 0 with hTDef2
  have hsub : fractionalIdealApproximationSet I ε ∩ fundDomain ⊆
      ⋃ a ∈ T, ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ fundDomain) := by
    rintro x ⟨⟨a, haI, ha0, b, hbMem, hx⟩, hxF⟩
    have hlt : ∀ w : InfinitePlace F, ε * w a < ρ ∧
        normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε < ρ := by
      intro w
      have h := hx w
      rw [← hKDef7, ← hSixRhoPow] at h
      have hLt := lt_of_pow_lt_pow_left₀ d (by positivity) h
      exact max_lt_iff.mp (by linarith)
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_erase.mpr ⟨ha0, hfin.mem_toFinset.mpr ⟨haI, fun w => ?_⟩⟩,
      ⟨b, hbMem, ?_⟩, hxF⟩
    · rw [hRDef2, lt_div_iff₀ hε, mul_comm]
      exact (hlt w).1
    · rw [mem_ball_iff_norm_at_place_lt]
      intro w
      have := (hlt w).2
      rwa [div_lt_iff₀ hε, mul_comm ρ] at this
  set m := volume (fractionalIdealApproximationSet I ε ∩ fundDomain) with hValMul
  have hVolBound : m * ENNReal.ofReal N ≤ (A.ncard : ℝ≥0∞) * volume B := by
    calc m * ENNReal.ofReal N
        ≤ (∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ fundDomain)) *
            ENNReal.ofReal N := by
          gcongr
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ fundDomain) *
            ENNReal.ofReal N := Finset.sum_mul _ _ _
      _ ≤ ∑ _a ∈ T, volume B := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha0, haMem⟩ := Finset.mem_erase.mp ha
          exact ideal_translate_volume_mul_norm_le hI (hfin.mem_toFinset.mp haMem).1 ha0
      _ = T.card * volume B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.ncard : ℝ≥0∞) * volume B := by
          gcongr
          rw [Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast Finset.card_erase_le
  set c : ℝ≥0 := convexBodyLTFactor F with hcDef
  have hVolMulBound : m * ENNReal.ofReal N * (ENNReal.ofReal N * volume fundDomain) ≤
      (c : ℝ≥0∞) * ENNReal.ofReal (ε * ρ) ^ d * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by
    calc m * ENNReal.ofReal N * (ENNReal.ofReal N * volume fundDomain)
        ≤ (A.ncard : ℝ≥0∞) * volume B * (ENNReal.ofReal N * volume fundDomain) := by gcongr
      _ = volume B * ((A.ncard : ℝ≥0∞) * (ENNReal.ofReal N * volume fundDomain)) := by ring
      _ ≤ volume B * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by gcongr
      _ = _ := by rw [hBDef4, volume_mixed_space_ball hEpsRhoPos]
  have hVolFundDom := volume_fundamentalDomain_latticeBasis F
  have hVolNeTop : volume fundDomain ≠ ⊤ := by rw [hDomainDef, hVolFundDom]; finiteness
  have hmNeTop : m ≠ ⊤ := ne_top_of_le_ne_top hVolNeTop (measure_mono Set.inter_subset_right)
  set vol := (volume fundDomain).toReal with hNormProdEq
  have hVolEq : vol = (2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)| := by
    rw [hNormProdEq, hDomainDef, hVolFundDom]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hVolPos : 0 < vol := by rw [hVolEq]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hdisc)
  have hVolSq : vol ^ 2 * 4 ^ nrComplexPlaces F = |(discr F : ℝ)| := by
    have h4 : ((2 : ℝ)⁻¹ ^ nrComplexPlaces F) ^ 2 * 4 ^ nrComplexPlaces F = 1 := by
      rw [← pow_mul, mul_comm (nrComplexPlaces F) 2, pow_mul, ← mul_pow]
      norm_num
    rw [hVolEq, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    linear_combination |(discr F : ℝ)| * h4
  have hReal := ENNReal.toReal_mono (by finiteness) hVolMulBound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hN.le,
    ENNReal.toReal_ofReal hEpsRhoPos.le, ENNReal.toReal_ofReal hRPos.le, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at hReal
  rw [← hNormProdEq] at hReal
  set mReal := m.toReal with hmReal
  have hmRealNonneg : 0 ≤ mReal := ENNReal.toReal_nonneg
  have hEpsRhoR : ε * ρ * R = ρ ^ 2 := by rw [hRDef2]; field_simp
  have hP : (36 : ℝ) ^ d * (ρ ^ d) ^ 2 = |(discr F : ℝ)| * N ^ 2 := by
    have : (6 * ρ) ^ d = K := hSixRhoPow
    rw [hKDef7, mul_pow] at this
    have hThirtySix : (36 : ℝ) ^ d = (6 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hThirtySix, ← mul_pow, this, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hrhs : (c : ℝ) * (ε * ρ) ^ d * (2 * c * R ^ d) = 2 * (c : ℝ) ^ 2 * (ρ ^ d) ^ 2 := by
    have : (ε * ρ) ^ d * R ^ d = (ρ ^ d) ^ 2 := by
      rw [← mul_pow, hEpsRhoR, ← pow_mul, ← pow_mul, mul_comm]
    linear_combination 2 * (c : ℝ) ^ 2 * this
  rw [hrhs] at hReal
  have hnum := convex_body_factor_sq_lt_pow F
  rw [← hcDef, ← hdDef] at hnum
  have hBoundN : mReal * vol * 36 ^ d * N ^ 2 ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| * N ^ 2 := by
    have hPowPos6 : (0 : ℝ) < 36 ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hReal hPowPos6.le]
  have hMainBound2 : mReal * vol * 36 ^ d ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| :=
    le_of_mul_le_mul_right hBoundN (by positivity)
  have hTwoMLtVol : 2 * mReal < vol := by
    have hPowPos6 : (0 : ℝ) < 36 ^ d := by positivity
    have : 2 * mReal * vol * 36 ^ d < vol * vol * 36 ^ d := by
      rw [← hVolSq] at hMainBound2
      have hV2 : 0 < vol ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hnum hV2]
    have h' : (2 * mReal) * (vol * 36 ^ d) < vol * (vol * 36 ^ d) := by linarith [this]
    exact lt_of_mul_lt_mul_right h' (by positivity)
  have hTwoMNeTop : 2 * m ≠ ⊤ := ENNReal.mul_ne_top (by simp) hmNeTop
  rw [← ENNReal.toReal_lt_toReal hTwoMNeTop hVolNeTop, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact hTwoMLtVol

end ArithmeticCore.NumberFields

end

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace ArithmeticCore.NumberFields

theorem exists_place_pow_ge_ideal_norm {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} {b : F}
    (hb : b ∈ I) (hNonneg6 : b ≠ 0) : ∃ w : InfinitePlace F, ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
        w b ^ finrank ℚ F := by
  classical
  have hI : I ≠ 0 := by
    rintro rfl
    exact hNonneg6 ((FractionalIdeal.mem_zero_iff _).mp hb)
  set S := FractionalIdeal.spanSingleton (𝓞 F)⁰ b with hS
  have hSI : S ≤ I := FractionalIdeal.spanSingleton_le_iff_mem.mpr hb
  have hS0 : S ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hNonneg6
  set J := I⁻¹ * S with hIndexJ
  have hIJ : I * J = S := by rw [hIndexJ, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  have hJ1 : J ≤ 1 := by
    calc J = I⁻¹ * S := rfl
      _ ≤ I⁻¹ * I := mul_le_mul_right hSI _
      _ = 1 := inv_mul_cancel₀ hI
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ1
  have hJNeBot : J₀ ≠ ⊥ := by
    rintro rfl
    apply hS0
    rw [← hIJ, ← hJ₀, FractionalIdeal.coeIdeal_bot, mul_zero]
  have hnorm : (FractionalIdeal.absNorm I : ℚ) ≤ |Algebra.norm ℚ b| := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F), ← hS, ← hIJ, map_mul, ← hJ₀,
      FractionalIdeal.coeIdeal_absNorm]
    have h1 : (1 : ℚ) ≤ (Ideal.absNorm J₀ : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hJNeBot (Ideal.absNorm_eq_zero_iff.mp h))
    exact le_mul_of_one_le_right (FractionalIdeal.absNorm_nonneg I) h1
  obtain ⟨v, -, hPlaceMax⟩ := Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w b)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  calc ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ b| : ℚ) : ℝ) := by
        exact_mod_cast hnorm
    _ = ∏ w : InfinitePlace F, w b ^ mult w := by rw [prod_eq_abs_norm]
    _ ≤ ∏ w : InfinitePlace F, v b ^ mult w := by
        gcongr with w
        exact hPlaceMax w (Finset.mem_univ w)
    _ = v b ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]

end ArithmeticCore.NumberFields

end
