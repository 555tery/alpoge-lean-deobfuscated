/- Reading edition
Proves the chart clearing statement by building a fractional ideal containing given
coordinates, comparing its norm with multiplicative heights, and bounding logarithms of
the ideal approximation constant.
-/

import P.NumberFields.P.PeriodBoundStatementInterfaces

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open NumberField Module ArithmeticCore.NumberFields
open StatementData (ht)
open ArithmeticCore.HeightElimination (logHouse)
open scoped nonZeroDivisors

namespace chartClearingOfBounds

variable {F : Type} [Field F] [NumberField F]

theorem log_house_le_log_of_infinite_place_le {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ v : InfinitePlace F, v (x : F) ≤ B) :
    logHouse x ≤ Real.log B := by
  unfold logHouse
  refine Real.log_le_log (by positivity) (max_le hB ?_)
  rw [house, pi_norm_le_iff_of_nonneg (by linarith)]
  intro φ
  rw [canonicalEmbedding.apply_at]
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

theorem finite_place_apply_le_one (w : FinitePlace F) (t : 𝓞 F) : w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

def withOneCoord {φ : Type} (x : φ → F) : Option φ → F := fun i => i.elim 1 x

theorem exists_common_denominator20 {φ : Type} [Fintype φ] (x : φ → F) :
    ∃ (n : ℕ) (y : Option φ → 𝓞 F), n ≠ 0 ∧ ∀ i, (y i : F) = n * withOneCoord x i := by
  classical
  choose m hm _ hmi using fun f => exists_nat_le_mulHeight₁ (x f)
  have hNatCastIntegral : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  have hint : ∀ i, IsIntegral ℤ (((∏ f, m f : ℕ) : F) * withOneCoord x i) := by
    intro i
    rcases i with _ | f
    · simpa [withOneCoord] using hNatCastIntegral (∏ f, m f)
    · have hsplit : ((∏ f, m f : ℕ) : F) * withOneCoord x (some f) =
          ((∏ g ∈ Finset.univ.erase f, m g : ℕ) : F) * (m f * x f) := by
        rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ f)]
        simp only [withOneCoord, Option.elim, Nat.cast_mul]
        ring
      rw [hsplit]
      exact (hNatCastIntegral _).mul (hmi f)
  exact ⟨∏ f, m f, fun i => ⟨_, hint i⟩,
    Finset.prod_ne_zero_iff.mpr fun f _ => hm f, fun i => rfl⟩

theorem mulHeight_withOne_le_prod {φ : Type} [Fintype φ] (x : φ → F) :
    Height.mulHeight (withOneCoord x) ≤ ∏ f, Height.mulHeight₁ (x f) := by
  classical
  have hx : ∀ f, (![x f, 1] : Fin 2 → F) ≠ 0 := fun f h => by simpa using congrFun h 1
  rw [Finset.prod_congr rfl fun f _ => Height.mulHeight₁_eq_mulHeight (x f),
      ← Height.mulHeight_fun_prod_eq hx]
  let indexIndicator : Option φ → φ → Fin 2 := fun i => i.elim (fun _ => 1) fun f g => if g = f then 0 else 1
  have : withOneCoord x = (fun I : φ → Fin 2 => ∏ a, (![x a, 1] : Fin 2 → F) (I a)) ∘ indexIndicator := by
    funext i
    rcases i with _ | f
    · simp [withOneCoord, indexIndicator]
    · simp only [withOneCoord, Option.elim, Function.comp, indexIndicator]
      rw [Finset.prod_eq_single f (fun g _ hg => by simp [hg]) (by simp)]
      simp
  rw [this]
  exact Height.mulHeight_comp_le _ _

theorem exists_fractionalIdeal_of_coords {φ : Type} [Fintype φ] (x : φ → F) : ∃ K : FractionalIdeal (𝓞 F)⁰ F,
    K ≠ 0 ∧ 1 ∈ K ∧
    (∀ f, x f ∈ K) ∧ (∀ k ∈ K, ∃ a : Option φ → 𝓞 F, k = a none + ∑ f, (a (some f) : F) * x f) ∧
    1 ≤ ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) ∧
    ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) * ∏ v : InfinitePlace F,
        (⨆ i, v (withOneCoord x i)) ^ v.mult =
      Height.mulHeight (withOneCoord x) := by
  classical
  obtain ⟨n, y, hn, hy⟩ := exists_common_denominator20 x
  have hNormBound2 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hCastYNeZero : (fun i => (y i : F)) ≠ 0 :=
      fun h => hNormBound2 (by simpa [hy, withOneCoord] using congrFun h none)
  have hy_ne : y ≠ 0 := fun h => hCastYNeZero (by funext i; simp [h])
  set S := Ideal.span (Set.range y) with hS4
  have hy0 : y none = (n : 𝓞 F) := RingOfIntegers.ext (by rw [hy]; simp [withOneCoord])
  have hnS : (n : 𝓞 F) ∈ S := hy0 ▸ Ideal.subset_span ⟨none, rfl⟩
  have hS : S ≠ ⊥ := fun h => hNormBound2 (by
    have h0 : (n : 𝓞 F) = 0 := by simpa [h] using hnS
    simpa using congrArg (fun t : 𝓞 F => (t : F)) h0)
  set K : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (S : FractionalIdeal (𝓞 F)⁰ F)
    with hKEq
  have hmem : ∀ k, k ∈ K ↔ ∃ t ∈ S, k = (n : F)⁻¹ * algebraMap (𝓞 F) F t := by
    intro k
    rw [hKEq, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨t, ht, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
  have hNormSPos : 0 < Ideal.absNorm S := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hNormSLePow : Ideal.absNorm S ≤ n ^ finrank ℚ F := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    refine Nat.le_of_dvd ?_ (Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.span_le.mpr (by simpa using hnS)))
    rw [Ideal.absNorm_span_natCast]
    positivity
  have hK : FractionalIdeal.absNorm K = ((n : ℚ)⁻¹) ^ finrank ℚ F * Ideal.absNorm S := by
    have h1 : ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) := by simp
    rw [hKEq, map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F),
        FractionalIdeal.coeIdeal_absNorm, h1,
      Algebra.norm_algebraMap, abs_of_nonneg (by positivity)]
  have hInvNormEq : ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) =
      (n : ℝ) ^ finrank ℚ F / Ideal.absNorm S := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [map_inv₀, hK]
    push_cast
    rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hKEq]
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hNormBound2))
      (FractionalIdeal.coeIdeal_ne_zero.mpr hS)
  · exact (hmem 1).mpr ⟨_, hnS, by simp [hNormBound2]⟩
  · intro f
    refine (hmem _).mpr ⟨y (some f), Ideal.subset_span ⟨some f, rfl⟩, ?_⟩
    rw [← RingOfIntegers.coe_eq_algebraMap, hy]
    simp [withOneCoord, hNormBound2]
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := (hmem k).mp hk
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
    refine ⟨c, ?_⟩
    rw [map_sum]
    simp only [map_mul]
    simp only [← RingOfIntegers.coe_eq_algebraMap, hy, Fintype.sum_option, withOneCoord, Option.elim]
    field_simp
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  · rw [hInvNormEq, le_div_iff₀ (by exact_mod_cast hNormSPos), one_mul]
    exact_mod_cast hNormSLePow
  · have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy_ne
    have hSmulEqCastY : (n : F) • withOneCoord x = fun i => ((y i : 𝓞 F) : F) := funext fun i => by simp [hy]
    rw [← Height.mulHeight_smul_eq_mulHeight (withOneCoord x) hNormBound2, hSmulEqCastY, NumberField.mulHeight_eq hCastYNeZero]
    have hsup : ∀ v : InfinitePlace F, (⨆ i, v (y i : F)) = n * ⨆ i, v (withOneCoord x i) := by
      intro v
      simp_rw [hy, map_mul]
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp
    simp_rw [hsup, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hInvNormEq]
    have hSR : (0 : ℝ) < Ideal.absNorm S := by exact_mod_cast hNormSPos
    have hFiniteProdEqInvNorm : ∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F) = (Ideal.absNorm S : ℝ)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hfin
    rw [hFiniteProdEqInvNorm]
    field_simp

theorem log_approxConstant_eq : Real.log (idealApproximationConstant F) =
    Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [idealApproximationConstant, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem log_root_discriminant_nonneg : 0 ≤ logRootDiscriminant F := by
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem log_degree_disc_le_fieldConstant : 1 + Real.log (finrank ℚ F) + logRootDiscriminant F ≤ fieldConstant2 F := le_rfl

theorem ideal_approximation_constant_pos4 : 0 < idealApproximationConstant F := by
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [idealApproximationConstant]
  positivity

theorem nine_lt_exp_three_and_36_lt : (9 : ℝ) < Real.exp 3 ∧ (36 : ℝ) < Real.exp 4 := by
  have he := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3, h4]
  constructor <;> nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 3,
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 4]

theorem log_nine_mul_sq_le : Real.log (9 * idealApproximationConstant F ^ 2) ≤ 4 * fieldConstant2 F := by
  have hc := ideal_approximation_constant_pos4 (F := F)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, log_approxConstant_eq]
  have hLogSumLtFour : Real.log 9 + 2 * Real.log 2 < 4 := by
    rw [show Real.log 9 + 2 * Real.log 2 = Real.log 36 by
      rw [show (36 : ℝ) = 9 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
                                         Real.log_pow]; push_cast; ring]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr nine_lt_exp_three_and_36_lt.2
  have := log_degree_disc_le_fieldConstant (F := F)
  push_cast
  linarith [log_root_discriminant_nonneg (F := F)]

theorem log_shifted_constant_le (k : ℕ) : Real.log ((9 + k) * idealApproximationConstant F) ≤ (k + 5) * fieldConstant2 F := by
  have hc := ideal_approximation_constant_pos4 (F := F)
  rw [Real.log_mul (by positivity) hc.ne', log_approxConstant_eq]
  have hk : Real.log (9 + k) ≤ Real.log 9 + k := by
    calc Real.log (9 + k) ≤ Real.log (9 * (1 + k)) :=
          Real.log_le_log (by positivity) (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      _ = Real.log 9 + Real.log (1 + k) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log 9 + k := by linarith [Real.log_le_sub_one_of_pos
                                 (by positivity : (0 : ℝ) < 1 + k)]
  have hLogNineLtThree : Real.log 9 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr nine_lt_exp_three_and_36_lt.1
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE := log_degree_disc_le_fieldConstant (F := F)
  have hOneLeFieldConstant : 1 ≤ fieldConstant2 F := by
    linarith [Real.log_natCast_nonneg (finrank ℚ F), log_root_discriminant_nonneg (F := F)]
  have : (k : ℝ) + 3 ≤ (k + 3) * fieldConstant2 F := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  linarith [log_root_discriminant_nonneg (F := F)]

theorem infinite_place_sub_le5 (v : InfinitePlace F) (a b : F) : v (a - b) ≤ v a + v b := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem place_sum_le {φ : Type} [Fintype φ] (v : InfinitePlace F) (z : φ → F) : v (∑ f, z f) ≤ ∑ f,
    v (z f) := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sum]
  exact norm_sum_le _ _

theorem one_le_ideal_approximation_constant : 1 ≤ idealApproximationConstant F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp log_root_discriminant_nonneg
  rw [idealApproximationConstant]
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem prod_mulHeight_eq_exp {φ : Type} [Fintype φ] (x : φ → F) :
    ∏ f, Height.mulHeight₁ (x f) = Real.exp (finrank ℚ F * ∑ f, ht (x f)) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [StatementData.ht, mul_div_cancel₀ _ hd, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos _)]

theorem ht_nonneg (x : F) : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end chartClearingOfBounds

open chartClearingOfBounds in
theorem chart_clearing_holds : chartClearingOfBounds := by
  intro hcover hFieldInput F _ _ φ _ x
  classical
  obtain ⟨K, hK0, h1K, hxK, hrep, hN1, hIdealSpec⟩ := exists_fractionalIdeal_of_coords x
  set invNorm : ℝ := ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) with norm_factor_eq_inv_norm
  set H := ∑ f, ht (x f) with hHDef
  set c := idealApproximationConstant F with hcEq
  set m : InfinitePlace F → ℝ := fun v => ⨆ i, v (withOneCoord x i) with hmDef
  have hc : 0 < c := ideal_approximation_constant_pos4
  have hd : 0 < finrank ℚ F := finrank_pos
  have hHNonneg : 0 ≤ H := Finset.sum_nonneg fun f _ => ht_nonneg (x f)
  have hm1 : ∀ v, 1 ≤ m v := fun v => Finite.le_ciSup_of_le none (by simp [withOneCoord])
  have hPlaceLeSup : ∀ v f, v (x f) ≤ m v := fun v f => Finite.le_ciSup_of_le (some f) le_rfl
  have hP1 : 1 ≤ ∏ v : InfinitePlace F, m v ^ v.mult := by
    exact Finset.one_le_prod₀ fun v _ => one_le_pow₀ (hm1 v)
  have hNormProdLeExp : invNorm * ∏ v : InfinitePlace F, m v ^ v.mult ≤ Real.exp (finrank ℚ F * H) := by
    rw [hIdealSpec, ← prod_mulHeight_eq_exp]
    exact mulHeight_withOne_le_prod x
  have hInvNormNonneg : 0 ≤ invNorm := by linarith
  have hInvNormLeExp : invNorm ≤ Real.exp (finrank ℚ F * H) := le_trans (le_mul_of_one_le_right hInvNormNonneg hP1) hNormProdLeExp
  set s : ℝ := invNorm ^ ((finrank ℚ F : ℝ)⁻¹) with hsDef
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by positivity)
  have hSqrtLe3 : s ≤ Real.exp H := by
    calc s ≤ Real.exp (finrank ℚ F * H) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow hInvNormNonneg hInvNormLeExp (by positivity)
      _ = Real.exp H := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
  have hProdSEqInvNorm : ∏ _v : InfinitePlace F, s ^ _v.mult = invNorm := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hsDef,
        Real.rpow_inv_natCast_pow hInvNormNonneg hd.ne']
  have hI0 : K⁻¹ ≠ 0 := inv_ne_zero hK0
  have hI : ∀ z ∈ K⁻¹, ∀ k ∈ K, ∃ t : 𝓞 F, (t : F) = z * k := fun z hz k hk => by
    obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff _).mp
        ((FractionalIdeal.mem_inv_iff hK0).mp hz k hk)
    exact ⟨t, ht⟩
  obtain ⟨u, hUNeZero2, hu⟩ := hFieldInput F K⁻¹ (fun _ => s) hI0 (fun _ => by positivity) hProdSEqInvNorm.symm.le
  obtain ⟨U, hU⟩ := hI u hUNeZero2 1 h1K
  rw [mul_one] at hU
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hUNeZero : U ≠ 0 := by
    rintro rfl
    have := (hu v₀).1
    simp only [← hU, map_zero] at this
    nlinarith
  have hCastUNeZero : (U : F) ≠ 0 := by exact_mod_cast hUNeZero
  have hSpanMulKNeZero : FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hCastUNeZero) hK0
  have hNormKNeZero : FractionalIdeal.absNorm K ≠ 0 := by rwa [Ne, FractionalIdeal.absNorm_eq_zero_iff]
  have hNormJ : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K) :
      ℚ) : ℝ) ≤
      ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
    have hInvAbsNorm : invNorm = (((FractionalIdeal.absNorm K : ℚ) : ℝ))⁻¹ := by
      rw [norm_factor_eq_inv_norm, map_inv₀]; push_cast; rfl
    have hNormKPos : (0 : ℝ) < ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
      have := FractionalIdeal.absNorm_nonneg K
      exact_mod_cast lt_of_le_of_ne this (Ne.symm hNormKNeZero)
    rw [map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F), Rat.cast_mul,
        ← InfinitePlace.prod_eq_abs_norm]
    calc (∏ v : InfinitePlace F, v (U : F) ^ v.mult) * ((FractionalIdeal.absNorm K : ℚ) : ℝ)
        ≤ (∏ v : InfinitePlace F, (3 * c * s) ^ v.mult) *
            ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
          gcongr with v
          rw [hU]
          exact (hu v).2
      _ = ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
          simp_rw [mul_pow (3 * c) s]
          rw [Finset.prod_mul_distrib, hProdSEqInvNorm, hInvAbsNorm, mul_assoc, inv_mul_cancel₀ hNormKPos.ne', mul_one]
  obtain ⟨Mf, hMfNeZero, hM⟩ := hFieldInput F _ (fun _ => 3 * c) hSpanMulKNeZero (fun _ => by positivity) hNormJ
  obtain ⟨k, hKMem, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hMfNeZero
  obtain ⟨M, hMk⟩ := hI u hUNeZero2 k hKMem
  rw [← hU] at hMk
  obtain ⟨a, rfl⟩ := hrep k hKMem
  set N : InfinitePlace F → ℝ := fun v => Real.exp H / m v with hNSpec
  have hNPos : ∀ v, 0 < N v := fun v => div_pos (Real.exp_pos _) (by linarith [hm1 v])
  have hInvNormLeProd : invNorm ≤ ∏ v : InfinitePlace F, N v ^ v.mult := by
    have hP0 : 0 < ∏ v : InfinitePlace F, m v ^ v.mult := by linarith
    simp_rw [hNSpec, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
        ← Real.exp_nat_mul,
      le_div_iff₀ hP0]
    exact hNormProdLeExp
  choose coverCenter coverRadius huf using fun f => hcover F K⁻¹ N hI0 hNPos hInvNormLeProd
      (mixedEmbedding F (a (some f) : F))
  choose t₀ ht₀ using fun f => hI (coverCenter f) (coverRadius f) 1 h1K
  choose t ht using fun f => hI (coverCenter f) (coverRadius f) (x f) (hxK f)
  set g : φ → 𝓞 F := fun f => a (some f) - t₀ f with hgDef
  set μ : 𝓞 F := a none + ∑ f, t f with hMuDef
  have hg : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ c * N v := by
    intro v f
    have := huf f v
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at this
    simpa [hgDef, ht₀] using this
  have hgx : ∀ (v : InfinitePlace F) f, v ((g f : F) * x f) ≤ c * Real.exp H := by
    intro v f
    rw [map_mul]
    calc v (g f : F) * v (x f) ≤ c * N v * m v :=
          mul_le_mul (hg v f) (hPlaceLeSup v f) (by positivity) (mul_pos hc (hNPos v)).le
      _ = c * Real.exp H := by
          rw [hNSpec]
          field_simp [(by linarith [hm1 v] : m v ≠ 0)]
  have heq : (M : F) = U * (∑ f, (g f : F) * x f + μ) := by
    rw [hMk, hMuDef, hgDef]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, ht₀, ht, mul_one]
    ring
  have hu' : ∀ v : InfinitePlace F, c * s ≤ v (U : F) ∧ v (U : F) ≤ 3 * c * s := fun v => hU ▸ hu v
  have hM' : ∀ v : InfinitePlace F, c * (3 * c) ≤ v (M : F) ∧ v (M : F) ≤ 3 * c * (3 * c) :=
      fun v => hMk ▸ hM v
  have hc1 : 1 ≤ c := one_le_ideal_approximation_constant
  have heH : 1 ≤ Real.exp H := Real.one_le_exp hHNonneg
  set B : ℝ := (9 + Fintype.card φ) * c * Real.exp H with hBDef
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ 9 + Fintype.card φ := by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
    rw [hBDef]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hLogBLe : Real.log B ≤ H + (Fintype.card φ + 5) * fieldConstant2 F := by
    rw [hBDef, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith [log_shifted_constant_le (F := F) (Fintype.card φ)]
  have hCMulExpLeB : c * Real.exp H ≤ B := by
    rw [hBDef, mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
        (by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)])
  have hPlaceULeB : ∀ v : InfinitePlace F, v (U : F) ≤ B := fun v => by
    rw [hBDef]
    calc v (U : F) ≤ 3 * c * s := (hu' v).2
      _ ≤ 3 * c * Real.exp H := by gcongr
      _ ≤ _ := by gcongr; linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  have hgB : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ B := fun v f => by
    refine (hg v f).trans (le_trans ?_ hCMulExpLeB)
    rw [hNSpec]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (hm1 v)) hc.le
  have hμB : ∀ v : InfinitePlace F, v (μ : F) ≤ B := fun v => by
    have hμ : (μ : F) = M / U - ∑ f, (g f : F) * x f := by
      rw [heq]
      field_simp
      ring
    have hvU : 0 < v (U : F) := by nlinarith [(hu' v).1]
    calc v (μ : F) ≤ v ((M : F) / U) + v (∑ f, (g f : F) * x f) := by
          rw [hμ]; exact infinite_place_sub_le5 _ _ _
      _ ≤ 9 * c + Fintype.card φ * (c * Real.exp H) := by
        gcongr
        · rw [map_div₀, div_le_iff₀ hvU]
          nlinarith [(hu' v).1, (hM' v).2]
        · calc v (∑ f, (g f : F) * x f) ≤ ∑ f, v ((g f : F) * x f) := place_sum_le _ _
            _ ≤ ∑ _f : φ, c * Real.exp H := Finset.sum_le_sum fun f _ => hgx v f
            _ = _ := by simp
      _ ≤ B := by
        rw [hBDef]
        nlinarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  refine ⟨g, U, M, μ, hUNeZero, ?_, ?_, ?_, heq, ?_⟩
  · rintro rfl
    have := (hM' v₀).1
    simp only [map_zero] at this
    nlinarith
  · refine (log_house_le_log_of_infinite_place_le (B := 9 * c ^ 2) (by nlinarith) fun v => ?_).trans log_nine_mul_sq_le
    nlinarith [(hM' v).2]
  · intro z hz
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hz
    refine le_trans (log_house_le_log_of_infinite_place_le hB1 fun v => ?_) hLogBLe
    rcases hz with rfl | rfl | ⟨f, rfl⟩
    · exact hPlaceULeB v
    · exact hμB v
    · exact hgB v f
  · intro w f
    obtain ⟨r, hr⟩ := hI u hUNeZero2 (x f) (hxK f)
    rw [hU, ← hr]
    exact finite_place_apply_le_one w r

end ArithmeticCore.NumberFields.Constants2
