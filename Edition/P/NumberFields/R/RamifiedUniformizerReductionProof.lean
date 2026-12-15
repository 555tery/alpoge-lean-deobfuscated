/- Reading edition
Derives the finite-place uniformizer bound from the ideal approximation hypothesis, using
house estimates and a logarithmic bound on the approximation constant by twice the field
constant.
-/

import P.NumberFields.P.PeriodBoundStatementInterfaces
import P.Arithmetic.P.PlaceValuationExactOrder

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open NumberField Module ArithmeticCore.HeightElimination
open scoped nonZeroDivisors

namespace ramifiedUniformizerReduction

variable {F : Type} [Field F] [NumberField F]

theorem house_le_of_infinite_place_bound (x : F) (B : ℝ) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _

theorem log_root_discriminant_nonneg : 0 ≤ logRootDiscriminant F :=
  div_nonneg ArithmeticCore.GridBoundary.SmallUnitReduction.log_abs_discr_nonneg31 (Nat.cast_nonneg _)

theorem log_ideal_approximation_constant_le : Real.log (idealApproximationConstant F) ≤ 2 * fieldConstant2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hL := log_root_discriminant_nonneg (F := F)
  have hl := Real.log_nonneg hd
  have h2 := Real.log_two_lt_d9
  rw [idealApproximationConstant, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow, fieldConstant2]
  push_cast
  nlinarith

theorem two_le_ideal_approximation_constant : 2 ≤ idealApproximationConstant F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp log_root_discriminant_nonneg
  have hOneLeSq : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  rw [idealApproximationConstant]
  nlinarith

end ramifiedUniformizerReduction

open ArithmeticCore.GridBoundary.SmallUnitReduction ramifiedUniformizerReduction in
theorem ramified_uniformizer_reduction : ramifiedUniformizerReduction := by
  intro bound F _ _ n A hA hfin hn
  classical
  have hnNonneg : ∀ w, 0 ≤ n w := fun w => (hn w).elim (fun h => h.ge)
      (fun h => (log_absNorm_pos3 w).le.trans h)
  set T := hfin.toFinset with hT
  have hsum : ∑ᶠ w, n w = ∑ w ∈ T, n w := finsum_eq_sum _ hfin
  have hSumNonneg : 0 ≤ ∑ᶠ w, n w := finsum_nonneg hnNonneg
  have hOneLeDeg : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by linarith
  have hE : 0 ≤ fieldConstant2 F :=
    add_nonneg (by linarith [Real.log_nonneg hOneLeDeg]) (log_root_discriminant_nonneg (F := F))
  have hrhs : 0 ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := div_nonneg (by linarith) hd.le
  by_cases hEmpty7 : T = ∅
  · refine ⟨1, ∅, one_ne_zero, ?_, by simp, ?_, ?_⟩
    · have h1 : logHouse (1 : 𝓞 F) = 0 := by
        rw [logHouse, max_eq_left (house_le_of_infinite_place_bound _ _ fun w => by simp), Real.log_one]
      rw [h1]
      linarith
    · intro w _
      left
      by_contra h
      have hw : w ∈ T := hfin.mem_toFinset.mpr h
      rw [hEmpty7] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [Finset.sum_empty]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  set k : FinitePlace F → ℕ := fun w =>
    ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ with hk
  choose a ha ha' using fun w => exists_exact_order_element w (k w)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
      (fun w => w.maximalIdeal.asIdeal)
    (fun w => k w + 1) (fun w _ => w.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext h)))
    (fun w => a w)
  set J : Ideal (𝓞 F) := ∏ w ∈ T, w.maximalIdeal.asIdeal ^ (k w + 1) with hIndexJ
  have hJNeBot : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun w _ =>
        pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.maximalIdeal.ne_bot)
  have hJLePow : ∀ w ∈ T, J ≤ w.maximalIdeal.asIdeal ^ (k w + 1) := fun w hw =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.maximalIdeal.asIdeal ^ (k v + 1)) hw)
  have hx1 : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJNeBot (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set N₀ : ℝ := (Ideal.absNorm J : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) with hN₀
  have hOneLeN0 : 1 ≤ N₀ := Real.one_le_rpow hx1 (inv_nonneg.mpr hd.le)
  have hProdEq : ∏ w : InfinitePlace F, N₀ ^ w.mult = (Ideal.absNorm J : ℝ) := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.rpow_inv_natCast_pow (by linarith) finrank_pos.ne']
  have hJNeZero : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero).mpr hJNeBot
  obtain ⟨u', hu', hClosed4⟩ := bound F (J : FractionalIdeal (𝓞 F)⁰ F) (fun _ => N₀) hJNeZero
      (fun _ => by linarith)
    (by rw [FractionalIdeal.coeIdeal_absNorm, hProdEq, Rat.cast_natCast]) (mixedEmbedding F (y : F))
  obtain ⟨j, hj, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu'
  set z : 𝓞 F := y - j with hz
  have hzw : ∀ w ∈ T, z ∈ w.maximalIdeal.asIdeal ^ k w ∧
      z ∉ w.maximalIdeal.asIdeal ^ (k w + 1) := by
    intro w hw
    have hy' := exact_order_of_congruent _ _ (ha w) (ha' w) (hy w hw)
    apply exact_order_of_congruent _ _ hy'.1 hy'.2
    have hzy : z - y = -j := by rw [hz]; ring
    rw [hzy]
    exact neg_mem (hJLePow w hw hj)
  have hPlaceLe : ∀ w : InfinitePlace F, w (z : F) ≤ idealApproximationConstant F * N₀ := by
    intro w
    have h := hClosed4 w
    have e : ((z : 𝓞 F) : F) = (y : F) - algebraMap (𝓞 F) F j := by rw [hz]; push_cast; rfl
    rwa [← map_sub, mixedEmbedding.normAtPlace_apply, ← e] at h
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty7
  have hzNe : z ≠ 0 := by
    intro h0
    exact (hzw w₀ hw₀).2 (h0 ▸ Ideal.zero_mem _)
  have hValuationEq : ∀ w ∈ T, w (z : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k w)⁻¹ :=
    fun w hw => place_eq_inv_norm_pow_of_exact_order w z _ (hzw w hw).1 (hzw w hw).2
  have hNegLogValuation : ∀ w ∈ T, -Real.log (w (z : F)) =
      k w * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    intro w hw
    rw [hValuationEq w hw, Real.log_inv, Real.log_pow, neg_neg]
  have hpos : ∀ w ∈ T, 0 < n w := fun w hw =>
    lt_of_le_of_ne (hnNonneg w) (Ne.symm (hfin.mem_toFinset.mp hw))
  have hLogNormLeN : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w hw =>
    (hn w).resolve_left (hpos w hw).ne'
  have hb := fun w (hw : w ∈ T) => ceil_div_bounds hA (hpos w hw) (log_absNorm_pos3 w)
  have hOneLeK : ∀ w ∈ T, 1 ≤ k w := fun w hw =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hpos w hw) (by
      have := log_absNorm_pos3 w
      have : (0 : ℝ) < A := by exact_mod_cast hA
      positivity))).ne'
  refine ⟨z, T.filter fun w => 2 ≤ k w, hzNe, ?_, ?_, ?_, ?_⟩
  · have hLogNormLe : Real.log (Ideal.absNorm J : ℝ) ≤ 3 * ∑ᶠ w, n w := by
      rw [hIndexJ, map_prod]
      simp_rw [map_pow]
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := two_le_absNorm4 w
        exact_mod_cast pow_ne_zero _ (by omega : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0)), hsum,
            Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact (hb w hw).2.1 (hLogNormLeN w hw)
    have hμ := two_le_ideal_approximation_constant (F := F)
    have hlh : logHouse z ≤ Real.log (idealApproximationConstant F) + Real.log N₀ := by
      rw [logHouse, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity)
          (max_le (by nlinarith) (house_le_of_infinite_place_bound _ _ hPlaceLe))
    have hN : Real.log N₀ ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := by
      rw [hN₀, Real.log_rpow (by linarith), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hLogNormLe hd.le
    linarith [log_ideal_approximation_constant_le (F := F)]
  · intro w hw
    obtain ⟨hMem81, hkBound6⟩ := Finset.mem_filter.mp hw
    refine ⟨?_, ?_⟩
    · rw [hValuationEq w hMem81]
      apply inv_lt_one_of_one_lt₀
      apply one_lt_pow₀ _ (by omega)
      have := two_le_absNorm4 w
      exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
    · rw [hNegLogValuation w hMem81]
      exact (hb w hMem81).1
  · intro w hw
    by_cases hMem81 : w ∈ T
    · right
      have hkBound6 : k w = 1 := by
        have := hOneLeK w hMem81
        by_contra h
        exact hw (Finset.mem_filter.mpr ⟨hMem81, by omega⟩)
      refine ⟨by rw [hValuationEq w hMem81, hkBound6, pow_one], ?_⟩
      have := (hb w hMem81).1
      rw [show ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ = 1 from hkBound6] at this
      simpa using this
    · left
      by_contra h
      exact hMem81 (hfin.mem_toFinset.mpr h)
  · calc ∑ w ∈ T.filter (fun w => 2 ≤ k w), -Real.log (w (z : F))
        ≤ ∑ w ∈ T.filter (fun w => 2 ≤ k w), 2 * n w / A := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨hMem81, hkBound6⟩ := Finset.mem_filter.mp hw
          rw [hNegLogValuation w hMem81]
          exact (hb w hMem81).2.2 hkBound6
      _ ≤ ∑ w ∈ T, 2 * n w / A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => div_nonneg (by linarith [hnNonneg w]) (Nat.cast_nonneg _))
      _ = 2 * (∑ᶠ w, n w) / A := by
          rw [hsum, Finset.mul_sum, Finset.sum_div]

end ArithmeticCore.NumberFields.Constants2
