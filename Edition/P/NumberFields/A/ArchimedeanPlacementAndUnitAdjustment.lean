/- Reading edition
Proves large-norm translates and archimedean placement bounds from ideal approximation,
and states modular lifting, unit adjustment and Witt determinant vanishing propositions
with explicit constants.
-/

import P.NumberFields.P.PeriodBoundStatementInterfaces

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open NumberField Module HeightElimination

namespace largeNormTranslateOfApprox

theorem log_root_discriminant_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

theorem log_three_mul_ideal_approximation_le (F : Type) [Field F] [NumberField F] :
    Real.log (3 * idealApproximationConstant F) ≤ 2 * fieldConstant2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL := log_root_discriminant_nonneg F
  have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hLogSixLt : Real.log 6 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith [Real.exp_one_gt_d9]
  have e : 3 * idealApproximationConstant F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := by
    unfold idealApproximationConstant; ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  unfold fieldConstant2
  push_cast
  nlinarith [mul_nonneg hl hL]

theorem norm_one_add_bounds {z : ℂ} {c r : ℝ} (hc : 0 ≤ c) (h : ‖(c : ℂ) - z‖ ≤ r) :
    1 + c - r ≤ ‖1 + z‖ ∧ ‖z‖ ≤ c + r := by
  constructor
  · have h1 : c - z.re ≤ ‖(c : ℂ) - z‖ := by
      have := Complex.re_le_norm ((c : ℂ) - z)
      simpa using this
    have h2 : (1 + z).re ≤ ‖1 + z‖ := Complex.re_le_norm _
    simp at h2
    linarith
  · calc ‖z‖ = ‖(c : ℂ) - ((c : ℂ) - z)‖ := by ring_nf
      _ ≤ ‖(c : ℂ)‖ + ‖(c : ℂ) - z‖ := norm_sub_le _ _
      _ ≤ c + r := by rw [Complex.norm_real, Real.norm_of_nonneg hc]; linarith

theorem normAtPlace_diag_sub_eq {F : Type} [Field F] [NumberField F] (c : InfinitePlace F → ℝ) (b : F)
    (w : InfinitePlace F) :
    mixedEmbedding.normAtPlace w
        (((fun v => c v.1, fun v => (c v.1 : ℂ)) :
            mixedEmbedding.mixedSpace F) - mixedEmbedding F b) =
      ‖(c w : ℂ) - w.embedding b‖ := by
  by_cases hw : w.IsReal
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp only [Prod.fst_sub, Pi.sub_apply, mixedEmbedding.mixedEmbedding_apply_isReal]
    rw [← InfinitePlace.embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real]
  · rw [InfinitePlace.not_isReal_iff_isComplex] at hw
    rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp only [Prod.snd_sub, Pi.sub_apply, mixedEmbedding.mixedEmbedding_apply_isComplex]

theorem exists_approx_energy {F : Type} [Field F] [NumberField F] (hcov : fractionalIdealApproximation) {g : 𝓞 F}
    (hg : g ≠ 0) (t : ℝ) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F,
      ‖((t * w (g : F) : ℝ) : ℂ) - w.embedding ((a * g : 𝓞 F) : F)‖ ≤
          idealApproximationConstant F * w (g : F) := by
  have hg' : (g : F) ≠ 0 := by exact_mod_cast hg
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (g : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hg'
  have hN : ∀ w : InfinitePlace F, 0 < w (g : F) := fun w => w.pos_iff.mpr hg'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F,
      w (g : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨u, hu, huCover⟩ := hcov F I (fun w => w (g : F)) hI0 hN hnorm
    (fun v => t * v.1 (g : F), fun v => ((t * v.1 (g : F) : ℝ) : ℂ))
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hu
  refine ⟨a, fun w => ?_⟩
  have h := huCover w
  rw [normAtPlace_diag_sub_eq (fun v => t * v (g : F))] at h
  simpa [Algebra.smul_def] using h

end largeNormTranslateOfApprox

open largeNormTranslateOfApprox in
theorem large_norm_translate_holds : largeNormTranslateOfApprox := by
  intro hcov F _ _ g X hg hX
  have hg' : (g : F) ≠ 0 := by exact_mod_cast hg
  have hμ : 0 < idealApproximationConstant F := by
    unfold idealApproximationConstant
    have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  have hfe : 0 ≤ fieldConstant2 F := by
    unfold fieldConstant2
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg hd
    have := log_root_discriminant_nonneg F
    positivity
  have h3μ : 3 * idealApproximationConstant F ≤ Real.exp X := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * idealApproximationConstant F)]
    exact Real.exp_le_exp.mpr ((log_three_mul_ideal_approximation_le F).trans hX)
  have hE := Real.exp_pos X
  obtain ⟨a, ha⟩ := exists_approx_energy hcov hg (Real.exp X)
  have hN : ∀ w : InfinitePlace F, 0 < w (g : F) := fun w => w.pos_iff.mpr hg'
  have hb : ∀ w : InfinitePlace F, Real.exp X / 2 * w (g : F) ≤ w ((1 + a * g : 𝓞 F) : F) ∧
      w (a : F) ≤ Real.exp (X + 1) := by
    intro w
    have hw := hN w
    obtain ⟨h1, h2⟩ := norm_one_add_bounds (by positivity) (ha w)
    have e1 : ((1 + a * g : 𝓞 F) : F) = 1 + ((a * g : 𝓞 F) : F) := by push_cast; ring
    have hm : ‖w.embedding ((a * g : 𝓞 F) : F)‖ = w (a : F) * w (g : F) := by
      rw [InfinitePlace.norm_embedding_eq]; push_cast; rw [map_mul]
    constructor
    · rw [← InfinitePlace.norm_embedding_eq w ((1 + a * g : 𝓞 F) : F), e1, map_add, map_one]
      nlinarith
    · rw [hm] at h2
      have h4 : w (a : F) ≤ Real.exp X + idealApproximationConstant F := by
        rw [← mul_le_mul_iff_of_pos_right hw]; linarith
      rw [Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨a, ?_, ?_⟩
  ·
    have hX1 : 0 ≤ X + 1 := by linarith
    show Real.log (max 1 (house ((a : 𝓞 F) : F))) ≤ X + 1
    rw [← Real.log_exp (X + 1)]
    refine Real.log_le_log (by positivity) (max_le (Real.one_le_exp hX1) ?_)
    show ‖canonicalEmbedding F (a : F)‖ ≤ _
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact (hb _).2
  ·
    have key : ∀ x : 𝓞 F, ∏ w : InfinitePlace F,
        w (x : F) ^ w.mult = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
      intro x
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast; rfl
    have hK : 0 < Real.exp X / 2 := by positivity
    have hNormBound : (Real.exp X / 2) ^ finrank ℚ F * |((Algebra.norm ℤ g : ℤ) : ℝ)| ≤
        |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)| := by
      rw [← key, ← key, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
      simp_rw [← mul_pow]
      gcongr with w
      exact (hb w).1
    have hg1 : (1 : ℝ) ≤ |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hg)
    have hPowPos : 0 < (Real.exp X / 2) ^ finrank ℚ F := by positivity
    have hle : (Real.exp X / 2) ^ finrank ℚ F ≤ max 1 |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)| :=
      le_max_of_le_right (by nlinarith)
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hLogBound28 := Real.log_le_log hPowPos hle
    rw [Real.log_pow, Real.log_div hE.ne' two_ne_zero, Real.log_exp] at hLogBound28
    show X - 1 ≤ Real.log (max 1 |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)|) / finrank ℚ F
    rw [le_div_iff₀ hd]
    have h2 : (X - 1) * finrank ℚ F ≤ finrank ℚ F * (X - Real.log 2) := by
      nlinarith [Real.log_two_lt_d9]
    linarith

end ArithmeticCore.NumberFields.Constants2

end

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open NumberField Height Module
open StatementData (ht)
open scoped nonZeroDivisors

namespace archimedeanBoundOfPlacement

theorem finprod_le_one_of_nonneg_of_le_one4 {α : Type*} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) : ∏ᶠ a,
    f a ≤ 1 := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _
  · rw [finprod_of_infinite_mulSupport hf]

theorem finite_place_integer_le_one8 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal v) x

theorem ht_div_nat_le_log_of_infinite_places_le {F : Type} [Field F] [NumberField F] (a : 𝓞 F) {m : ℕ} (hm : 0 < m)
    (ha : ∀ w : InfinitePlace F, w (a : F) ≤ m) : ht ((a : F) / m) ≤ Real.log m := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hm0 : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
  have hx : ![(a : F), (m : F)] ≠ 0 := fun h => hm0 (by simpa using congrFun h 1)
  have hInfSupNonneg : ∀ w : InfinitePlace F, 0 ≤ ⨆ i, w (![(a : F), (m : F)] i) := fun w =>
    Real.iSup_nonneg fun _ => apply_nonneg _ _
  have hinf : ∀ w : InfinitePlace F, (⨆ i, w (![(a : F), (m : F)] i)) ≤ m := fun w =>
    ciSup_le fun i => by fin_cases i <;> simp [ha w, InfinitePlace.map_natCast]
  have hFinSupNonneg : ∀ v : FinitePlace F, 0 ≤ ⨆ i, v (![(a : F), (m : F)] i) := fun v =>
    Real.iSup_nonneg fun _ => apply_nonneg _ _
  have hfin : ∀ v : FinitePlace F, (⨆ i, v (![(a : F), (m : F)] i)) ≤ 1 := fun v =>
    ciSup_le fun i => by
      fin_cases i
      · exact finite_place_integer_le_one8 v a
      · simpa using finite_place_integer_le_one8 v (m : 𝓞 F)
  have hH : mulHeight ![(a : F), (m : F)] ≤ (m : ℝ) ^ finrank ℚ F := by
    rw [NumberField.mulHeight_eq hx, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    calc _ ≤ (∏ w : InfinitePlace F, (m : ℝ) ^ w.mult) * 1 :=
          mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hInfSupNonneg w) _)
            fun w _ => pow_le_pow_left₀ (hInfSupNonneg w) (hinf w) _) (finprod_le_one_of_nonneg_of_le_one4 hFinSupNonneg hfin)
            (finprod_nonneg hFinSupNonneg) (Finset.prod_nonneg fun _ _ => by positivity)
      _ = _ := mul_one _
  have hLogBound28 : logHeight₁ ((a : F) / m) ≤ finrank ℚ F * Real.log m := by
    rw [logHeight₁_div_eq_logHeight, logHeight_eq_log_mulHeight, ← Real.log_pow]
    exact Real.log_le_log (mulHeight_pos _) hH
  unfold StatementData.ht
  rw [div_le_iff₀ hd]
  linarith

end archimedeanBoundOfPlacement

open archimedeanBoundOfPlacement in
theorem archimedean_bound_holds : archimedeanBoundOfPlacement := by
  intro hB F _ _ n hn
  set d : ℝ := (finrank ℚ F : ℝ) with hdDef
  set M : ℝ := (∑ w : InfinitePlace F, w.mult * n w) / d with hMDef4
  set μ : ℝ := idealApproximationConstant F with hMu4
  have hOneLeD : 1 ≤ d := by
    have : 1 ≤ finrank ℚ F := Module.finrank_pos
    rw [hdDef]
    exact_mod_cast this
  have hdPos : 0 < d := by linarith
  have hLogDNonneg : 0 ≤ Real.log d := Real.log_nonneg hOneLeD
  have hD : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  have hLogMu : Real.log μ = Real.log 2 + 2 * Real.log d + logRootDiscriminant F := by
    rw [hMu4, idealApproximationConstant, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num)
      (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hμ0 : 0 < μ := by rw [hMu4, idealApproximationConstant]; positivity
  have hμ1 : 1 ≤ μ := by
    have : 0 ≤ Real.log μ := by rw [hLogMu]; have :=
                                  Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
    rwa [Real.log_nonneg_iff hμ0] at this
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = d := by
    rw [hdDef]; exact_mod_cast InfinitePlace.sum_mult_eq
  have hMBound : 0 ≤ M := div_nonneg (Finset.sum_nonneg fun w _ =>
      mul_nonneg (Nat.cast_nonneg _) (hn w)) hdPos.le
  have hnorm : ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (M - n w) ^ w.mult := by
    rw [FractionalIdeal.absNorm_one]
    have h : ∏ w : InfinitePlace F, Real.exp (M - n w) ^ w.mult = 1 := by
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum]
      rw [Real.exp_eq_one_iff]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hMDef4]
      field_simp
      ring
    rw [h]; simp
  obtain ⟨u₁, hu₁, hu⟩ := hB F 1 (fun w => Real.exp (M - n w)) one_ne_zero
      (fun _ => Real.exp_pos _) hnorm
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu₁
  set m : ℕ := ⌈3 * μ * Real.exp (M + 1)⌉₊
  have hMGe : 3 * μ * Real.exp (M + 1) ≤ m := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 3 * μ * Real.exp (M + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hMGe
  have hm_pos : 0 < m := by exact_mod_cast hm0
  have hOneLeMuExp : 1 ≤ μ * Real.exp (M + 1) := by
    have : 1 ≤ Real.exp (M + 1) := Real.one_le_exp (by linarith)
    nlinarith
  have hLogMLower : Real.log 3 + Real.log μ + (M + 1) ≤ Real.log m := by
    have h := Real.log_le_log (by positivity) hMGe
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne',
        Real.log_exp] at h
  have hLogMUpper : Real.log m ≤ Real.log 4 + Real.log μ + (M + 1) := by
    have h4 : (m : ℝ) ≤ 4 * μ * Real.exp (M + 1) := by nlinarith
    have h := Real.log_le_log hm0 h4
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne',
        Real.log_exp] at h
  have hLogFour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hLogTwoLt := Real.log_two_lt_d9
  refine ⟨(algebraMap (𝓞 F) F a) / m, ?_, fun w => ?_⟩
  ·
    have ha : ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F a) ≤ m := by
      intro w
      refine (hu w).2.trans (le_trans ?_ hMGe)
      have : Real.exp (M - n w) ≤ Real.exp (M + 1) := Real.exp_le_exp.2 (by linarith [hn w])
      change 3 * μ * Real.exp (M - n w) ≤ _
      gcongr
    have hAEst := ht_div_nat_le_log_of_infinite_places_le a hm_pos ha
    have hE : 1 + Real.log d + logRootDiscriminant F ≤ fieldConstant2 F := by
      unfold fieldConstant2
      nlinarith [mul_nonneg hLogDNonneg hD]
    exact hAEst.trans (by linarith)
  ·
    have hPlacePos : 0 < w (algebraMap (𝓞 F) F a) :=
      lt_of_lt_of_le (by change 0 < μ * Real.exp (M - n w); positivity) (hu w).1
    have hLogLower : Real.log μ + (M - n w) ≤ Real.log (w (algebraMap (𝓞 F) F a)) := by
      have h := Real.log_le_log (by change 0 < μ * Real.exp (M - n w); positivity) (hu w).1
      change Real.log (μ * Real.exp (M - n w)) ≤ _ at h
      rwa [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    have hLogUpper : Real.log (w (algebraMap (𝓞 F) F a)) ≤ Real.log 3 + Real.log μ + (M - n w) := by
      have h := Real.log_le_log hPlacePos (hu w).2
      change _ ≤ Real.log (3 * μ * Real.exp (M - n w)) at h
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne',
        Real.log_exp] at h
    rw [map_div₀, InfinitePlace.map_natCast, Real.log_div hPlacePos.ne' hm0.ne']
    constructor <;> linarith

end ArithmeticCore.NumberFields.Constants2

end

noncomputable section
namespace ArithmeticCore.ExtendedVars.ArithmeticHeightEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
  ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open StatementData (ht)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (IsLiftData)

def nonsingularModularLift : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ],
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
      (∀ i, logHouse (y i) ≤ Y) →
    L + Y + 20 * (Fintype.card μ + 1) * fieldConstant2 F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤
               Real.log w - L + 20 * (Fintype.card μ + 1) * fieldConstant2 F ∧
      logHouse (t b) ≤ 2 * Real.log w ∧ logHouse (v b i) ≤ 2 * Real.log w

def unitAdjustmentConstant (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ) : ℕ :=
  ⌈100 * (A + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)⌉₊

def MultipointApproximationBound : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ),
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), fieldConstant2 F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHouse (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ logHouse (w f s i) ≤ ν) ∧
      (∀ f, logHouse (y f) ≤ ν' ∧ logHouse (g f) ≤ unitAdjustmentConstant ζ φ A C * J) ∧ ν ≤ unitAdjustmentConstant ζ φ A C * J ∧
      ν' ≤ unitAdjustmentConstant ζ φ A C * J ∧ U ≠ 0 ∧ logHouse U ≤ unitAdjustmentConstant ζ φ A C * J ∧ M ≠ 0 ∧
      logHouse M ≤ unitAdjustmentConstant ζ φ A C * fieldConstant2 F ∧ logHouse μ ≤ unitAdjustmentConstant ζ φ A C * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + negLogPlaceSum β a b / finrank ℚ F ≤ logNorm2 U + unitAdjustmentConstant ζ φ A C * fieldConstant2 F

def TorsionCoordinateConstruction : Prop := differentDenominatorBound → boundedIntegralRemainder → nonsingularModularLift
def residueToUnitAdjustment : Prop := AuxiliaryBounds4 → dominatingIntegralCombination → integralChartClearing → MultipointApproximationBound

end ArithmeticCore.ExtendedVars.ArithmeticHeightEstimates

end

noncomputable section
namespace ArithmeticCore.ExtendedVars.ArithmeticHeightEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
  ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (IsLiftData)

def wittDeterminantVanishing : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (ResidueClosureWittVectors p)) (num : β → MvPolynomial α (ResidueClosureWittVectors p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : AuxiliaryRelationVar α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        IsLiftData p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x :
        AuxiliaryRelationVar α β μ → ResidueClosureWittVectors p,
      vanishesOnWittNullSpace p n 3 k' x (clearedSubstitution den num e E mon) (auxSlotVar u) (auxSlotWeight a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def wittVanishingOfInputs : Prop := QuantitativeInputs → wittDeterminantVanishing

end ArithmeticCore.ExtendedVars.ArithmeticHeightEstimates

end
