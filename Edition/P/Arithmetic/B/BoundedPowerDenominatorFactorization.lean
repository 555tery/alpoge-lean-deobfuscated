/- Reading edition
Constructs integral factorizations x = t uᵐ using local denominator exponents and ideal
norms, with explicit height and archimedean bounds.
-/

import P.Arithmetic.I.IntegralModelsAndGoodReductionBounds
import P.Arithmetic.M.MinkowskiSmallIdealElement
import P.Arithmetic.H.HeightFromNormAndFinitePlaces
import P.Arithmetic.B.BoundedFractionRepresentation
import P.Arithmetic.I.IntegralLiftsAndHouseBounds

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Module IsDedekindDomain

namespace Construction3
variable {F : Type} [Field F] [NumberField F]

def denominatorExponent5 (v : HeightOneSpectrum (𝓞 F)) (t : F) : ℕ := (WithZero.log (v.valuation F t)).toNat

theorem valuation_le_exp_denominatorExponent (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    v.valuation F t ≤ WithZero.exp ((denominatorExponent5 v t : ℕ) : ℤ) :=
  WithZero.le_exp_of_log_le (Int.self_le_toNat _)

theorem mem_ideal_pow_of_mul_integral {v : HeightOneSpectrum (𝓞 F)} {t : F} (ht : t ≠ 0) {y : 𝓞 F}
    (hy : v.valuation F (t * y) ≤ 1) : y ∈ v.asIdeal ^ denominatorExponent5 v t := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
  have h0 : v.valuation F t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have hExp : v.valuation F t = WithZero.exp (WithZero.log (v.valuation F t)) := (WithZero.exp_log h0).symm
  rw [map_mul, hExp] at hy
  unfold denominatorExponent5
  generalize WithZero.log (v.valuation F t) = k at hy
  rcases le_or_gt k 0 with hkReal | hkReal
  · rw [Int.toNat_of_nonpos hkReal]
    simpa using HeightOneSpectrum.valuation_le_one (K := F) v y
  · rw [Int.toNat_of_nonneg hkReal.le]
    calc v.valuation F (y : F) = WithZero.exp (-k) * (WithZero.exp k * v.valuation F (y : F)) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-k) * 1 := mul_le_mul' le_rfl hy
      _ = _ := mul_one _

theorem exists_mul_pow_integral {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ v ∉ S, v.valuation F t ≤ 1) {y : 𝓞 F}
    (hy : y ∈ ∏ v ∈ S, v.asIdeal ^ ((denominatorExponent5 v t + m - 1) / m)) :
    ∃ x : 𝓞 F, (x : F) = t * (y : F) ^ m := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (t * (y : F) ^ m)
    fun v => by
      rw [map_mul, map_pow]
      by_cases hWitness : v ∈ S
      · have hle : (∏ v ∈ S, v.asIdeal ^ ((denominatorExponent5 v t + m - 1) / m)) ≤
            v.asIdeal ^ ((denominatorExponent5 v t + m - 1) / m) :=
          Ideal.prod_le_inf.trans (Finset.inf_le (f := fun v => v.asIdeal ^ ((denominatorExponent5 v t + m - 1) / m)) hWitness)
        have hyv : y ∈ v.asIdeal ^ ((denominatorExponent5 v t + m - 1) / m) := hle hy
        have hVal2 := (HeightOneSpectrum.intValuation_le_pow_iff_mem v y _).2 hyv
        rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)] at hVal2
        have hq := Nat.div_add_mod (denominatorExponent5 v t + m - 1) m
        have hr := Nat.mod_lt (denominatorExponent5 v t + m - 1) (by omega : 0 < m)
        have hle : (denominatorExponent5 v t : ℤ) ≤ (m : ℤ) * (((denominatorExponent5 v t + m - 1) / m : ℕ) : ℤ) := by
          have : denominatorExponent5 v t ≤ m * ((denominatorExponent5 v t + m - 1) / m) := by omega
          exact_mod_cast this
        calc v.valuation F t * v.valuation F (y : F) ^ m
            ≤ WithZero.exp ((denominatorExponent5 v t : ℕ) : ℤ) *
                WithZero.exp (-(((denominatorExponent5 v t + m - 1) / m : ℕ) : ℤ)) ^ m :=
              mul_le_mul' (valuation_le_exp_denominatorExponent v t) (pow_le_pow_left' hVal2 m)
          _ = WithZero.exp ((denominatorExponent5 v t : ℤ) - m * (((denominatorExponent5 v t + m - 1) / m : ℕ) : ℤ)) := by
              rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]; congr 1; ring
          _ ≤ 1 := by rw [WithZero.exp_le_one_iff]; linarith
      · calc v.valuation F t * v.valuation F (y : F) ^ m ≤ 1 * 1 ^ m :=
              mul_le_mul' (hS v hWitness) (pow_le_pow_left' (HeightOneSpectrum.valuation_le_one (K := F) v y) m)
          _ = 1 := by rw [one_pow, one_mul]
  exact ⟨x, hx⟩

theorem denominator_norm_prod_le_exp_height (S : Finset (HeightOneSpectrum (𝓞 F))) {t : F} (ht : t ≠ 0) :
    ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ denominatorExponent5 v t : ℕ) : ℝ) ≤
      Real.exp (finrank ℚ F * StatementData.ht t - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))) := by
  obtain ⟨a', c', hDenomMem, hDivEq2⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hDenomMem
  have hUnitRelation : (a' : F) / (c' : F) = t := hDivEq2
  have hcPrimeNeZero : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have hPowAux4 : (a' : F) = t * c' := by rw [← hUnitRelation]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, hSpanEq⟩ := (Ideal.dvd_iff_le).2 hle
  have hSpanNeBot : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJNe : J ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hSpanEq; exact hSpanNeBot hSpanEq
  have hPairNeBot : Ideal.span {a', c'} ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at hSpanEq; exact hSpanNeBot hSpanEq
  have key : (S.inf fun v => v.asIdeal ^ denominatorExponent5 v t) = ∏ v ∈ S, v.asIdeal ^ denominatorExponent5 v t :=
    HeightOneSpectrum.inf_pow_eq_prod S (fun v => denominatorExponent5 v t) (fun v => v) (fun _ _ _ _ h => h)
  have hUpper6 : J ≤ ∏ v ∈ S, v.asIdeal ^ denominatorExponent5 v t := by
    rw [← key]
    refine Finset.le_inf fun v _ y hy => mem_ideal_pow_of_mul_integral ht ?_
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [hSpanEq]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast congrArg (fun r : 𝓞 F => (r : F)) hz
    have hzt : t * (y : F) = z := by
      apply mul_right_cancel₀ hcPrimeNeZero; rw [hz', hPowAux4]; ring
    rw [hzt]; exact HeightOneSpectrum.valuation_le_one (K := F) v z
  have hJNormNe : Ideal.absNorm J ≠ 0 := fun h => hJNe (Ideal.absNorm_eq_zero_iff.1 h)
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hUpper6
  rw [map_prod] at hdvd
  simp only [map_pow] at hdvd
  have hle' : ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ denominatorExponent5 v t : ℕ) : ℝ) ≤ Ideal.absNorm J := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hJNormNe) hdvd
  refine hle'.trans (le_of_eq ?_)
  have hJNormPos : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJNormNe
  have hNormPairPos : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => hPairNeBot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : ArithmeticCore.F.logNorm2 c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [hSpanEq, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold ArithmeticCore.F.logNorm2
    rw [← Real.log_mul hNormPairPos.ne' hJNormPos.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  have hOneLeF := ArithmeticCore.F.height_norm_formula F a' c' hc0
  rw [hUnitRelation, hnorm] at hOneLeF
  rw [← Real.exp_log hJNormPos]; congr 1; linarith

theorem rounded_ideal_norm_pow_le (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F) (m : ℕ) :
    Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ ((denominatorExponent5 v t + m - 1) / m)) ^ m ≤
      (∏ v ∈ S, Ideal.absNorm v.asIdeal ^ denominatorExponent5 v t) * (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ m := by
  rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun v _ => ?_
  have hN : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  rw [map_pow, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hN (by have := Nat.div_mul_le_self (denominatorExponent5 v t + m - 1) m; omega)

theorem log_norm_eq_sum_infinite_places {y : 𝓞 F} (hy : y ≠ 0) :
    ArithmeticCore.F.logNorm2 y = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) := by
  have point_count_hypotheses_is_formula : (y : F) ≠ 0 := by exact_mod_cast hy
  unfold ArithmeticCore.F.logNorm2
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  have h3 : |((Algebra.norm ℤ y : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (y : F) ^ w.mult := by
    rw [h1, ← h2]; push_cast; rfl
  rw [h3, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.2 point_count_hypotheses_is_formula) _).ne')]
  exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _

theorem factorization_terms_le_cube {d m : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    2 * m * d ≤ (10 * m * d) ^ 3 ∧ 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ (10 * m * d) ^ 3 ∧
      2 * m * ((d + 2) ^ 2 + 1) ≤ (10 * m * d) ^ 3 := by
  have hCubeLe : m ≤ m ^ 3 := by simpa using pow_le_pow_right₀ hm (show 1 ≤ 3 by norm_num)
  have hDSqLeCube : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
  have hMulLe : m * d ^ 2 ≤ m ^ 3 * d ^ 3 := mul_le_mul hCubeLe hDSqLeCube (by positivity) (by positivity)
  have h1 : (d + 2) ^ 2 + 2 * d + 4 ≤ 15 * d ^ 2 := by nlinarith
  have h2 : 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ 30 * (m * d ^ 2) := by nlinarith
  have h3 : (10 * m * d) ^ 3 = 1000 * (m ^ 3 * d ^ 3) := by ring
  have h4 : d ≤ d ^ 2 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 2 by norm_num)
  refine ⟨?_, by nlinarith, by nlinarith⟩
  nlinarith


theorem exists_point_of_bounded {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} {Y : ℝ} (hScalarCondition : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1)
    (hY : 1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Y) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧
      ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (StatementData.ht t + 2 * m * Y - Real.log (max 1 (w t))) := by
  have hTranslatedDist : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := hmPos.ne'
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hSigma : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  obtain ⟨σ, hSigmaDef⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  rw [hSigmaDef] at hSigma hY
  have hLD : ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F = 1 + Real.log |(discr F : ℝ)| := rfl
  have hOff2 : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hfin := denominator_norm_prod_le_exp_height S hScalarCondition
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  obtain ⟨L, hL⟩ : ∃ L, StatementData.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  have hAbsNLe : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, hbDef⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((denominatorExponent5 v t + m - 1) / m) = b := ⟨_, rfl⟩
  have hSizeEq2 := rounded_ideal_norm_pow_le S t m
  rw [hbDef] at hSizeEq2
  have hNormAux8 : Ideal.absNorm b ≠ 0 := by
    rw [← hbDef, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (hAbsNLe v)
  have hb : b ≠ ⊥ := fun h0 => hNormAux8 (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← hSigmaDef, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (hAbsNLe v))).symm
  have hNormPowLe : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * StatementData.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ denominatorExponent5 v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast hSizeEq2
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * StatementData.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have hNormLe19 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * StatementData.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * StatementData.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * StatementData.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact hNormPowLe
  obtain ⟨T, hT⟩ : ∃ T : InfinitePlace F → ℝ,
      T = fun w => Real.exp (-ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + (L - Real.log (max 1 (w t))) / m) := ⟨_, rfl⟩
  have hCompare : (Ideal.absNorm b : ℝ) ≤ ∏ w, T w ^ w.mult := by
    have e2 : ∏ w, T w ^ w.mult =
        Real.exp (-((finrank ℚ F : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) + ((finrank ℚ F : ℝ) * L - Λ) / m) := by
      rw [hT]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      have : ∀ w : InfinitePlace F, (w.mult : ℝ) * (-ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + (L - Real.log (max 1 (w t))) / m) =
          (w.mult : ℝ) * (-ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + L / m) - (w.mult : ℝ) * Real.log (max 1 (w t)) / m :=
        fun w => by ring
      rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib, hOff2, ← Finset.sum_div, hΛ]
      ring
    rw [e2]
    refine hNormLe19.trans (Real.exp_le_exp.2 ?_)
    have e3 : ((finrank ℚ F : ℝ) * L - Λ) / m - ((finrank ℚ F : ℝ) * StatementData.ht t - Λ) / m =
        2 * (finrank ℚ F : ℝ) * Y := by
      rw [← hL]; field_simp; ring
    have k1_2 : σ ≤ (finrank ℚ F : ℝ) * σ := le_mul_of_one_le_left hSigma hTranslatedDist
    have k2 : (finrank ℚ F : ℝ) * (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + σ) ≤ (finrank ℚ F : ℝ) * Y :=
      mul_le_mul_of_nonneg_left (by rw [hLD]; linarith) (by linarith)
    have hLower8 : 0 ≤ (finrank ℚ F : ℝ) * Y := mul_nonneg (by linarith) (by linarith [Real.log_nonneg hD])
    linarith
  obtain ⟨u, hUpperBound7, hu0, huw⟩ :=
    ArithmeticCore.F.minkowski_small_ideal_element F b hb T (fun w => by rw [hT]; exact Real.exp_pos _) hCompare
  rw [← hbDef] at hUpperBound7
  obtain ⟨x, hx⟩ := exists_mul_pow_integral hm hS hUpperBound7
  refine ⟨x, u, hu0, hx, fun w => ?_⟩
  have hw := huw w
  rw [hT] at hw
  simp only at hw
  rw [← Real.exp_add, add_neg_cancel_left] at hw
  rw [map_pow, hL]
  calc w (u : F) ^ m ≤ Real.exp ((L - Real.log (max 1 (w t))) / m) ^ m :=
        pow_le_pow_left₀ (w.1.nonneg _) hw m
    _ = Real.exp (L - Real.log (max 1 (w t))) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]

theorem span_norm_and_logNorm_bounds {t : F} {m : ℕ} {L : ℝ} (hSq : ∀ w : InfinitePlace F, 1 / 2 ≤ w t) (hScalarCondition : t ≠ 0)
    {x u : 𝓞 F} (hu0 : u ≠ 0) (hx : (x : F) = t * (u : F) ^ m)
    (hPlaceBound9 : ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (L - Real.log (max 1 (w t)))) :
    Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) ≤ finrank ℚ F * (L - StatementData.ht t) ∧
      (finrank ℚ F : ℝ) * StatementData.ht t - finrank ℚ F ≤ ArithmeticCore.F.logNorm2 x := by
  have hOff2 : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero hScalarCondition (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hum : ((u ^ m : 𝓞 F) : F) = (u : F) ^ m := by push_cast; rfl
  have hUPowNe : u ^ m ≠ 0 := pow_ne_zero _ hu0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  have hfr := ArithmeticCore.F.height_norm_formula F x (u ^ m) hUPowNe
  have hxt : (x : F) / ((u ^ m : 𝓞 F) : F) = t := by rw [hum, hx]; field_simp
  rw [hxt, hΛ] at hfr
  have hUPowBound : ArithmeticCore.F.logNorm2 (u ^ m) ≤ (finrank ℚ F : ℝ) * L - Λ := by
    rw [log_norm_eq_sum_infinite_places hUPowNe, ← hΛ, ← hOff2 L, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hum, Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF))]
    exact hPlaceBound9 w
  have hNonneg : Ideal.span {x, u ^ m} ≠ ⊥ := by
    intro h0
    have : x ∈ Ideal.span {x, u ^ m} := Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have hLogNormNonneg4 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) := Real.log_natCast_nonneg _
  have hLogUpper5 : ArithmeticCore.F.logNorm2 x =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w t) + ArithmeticCore.F.logNorm2 (u ^ m) := by
    rw [log_norm_eq_sum_infinite_places hx0, log_norm_eq_sum_infinite_places hUPowNe, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hx, hum, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 hScalarCondition).ne'
      (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF)).ne', mul_add]
  have hs : ∑ w : InfinitePlace F, (w.mult : ℝ) * (-1) ≤ ∑ w : InfinitePlace F,
      ((w.mult : ℝ) * Real.log (w t) - (w.mult : ℝ) * Real.log (max 1 (w t))) := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases le_total 1 (w t) with h1 | h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1, Real.log_one, sub_zero]
      have h4 := Real.log_le_log (by norm_num) (hSq w)
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
  rw [hOff2, Finset.sum_sub_distrib, hΛ] at hs
  constructor
  · rw [mul_sub]; linarith
  · linarith

end Construction3

open Construction3 in
theorem factorization_data_exists : Construction3 := by
  intro d m F _ _ S t Y hd hm hSq hS hY
  subst hd
  have hTranslatedDist : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := hmPos.ne'
  have hPlaceLower : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := hSq w.embedding; rwa [w.norm_embedding_eq] at this
  have hScalarCondition : t ≠ 0 := by
    intro h0
    have := hPlaceLower (inferInstance : Nonempty (InfinitePlace F)).some
    rw [h0, map_zero] at this; norm_num at this
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hSigma : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have hYBound : 1 + Real.log |(discr F : ℝ)| ≤ Y := by linarith
  have hCCondition : 0 ≤ Y := by linarith
  have hh : 0 ≤ StatementData.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, hPlaceBound9⟩ := exists_point_of_bounded hScalarCondition hm hS hY
  obtain ⟨hLogNonneg44, hGramLower2⟩ := span_norm_and_logNorm_bounds hPlaceLower hScalarCondition hu0 hx hPlaceBound9
  obtain ⟨L, hL⟩ : ∃ L, StatementData.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  rw [hL] at hPlaceBound9 hLogNonneg44
  have hLBound : 0 ≤ L := by rw [← hL]; positivity
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero hScalarCondition (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L := fun w => by
    have hwt : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    rw [hx, map_mul]
    calc w t * w ((u : F) ^ m) ≤ Real.exp (Real.log (max 1 (w t))) * Real.exp (L - Real.log (max 1 (w t))) :=
          mul_le_mul hwt (hPlaceBound9 w) (w.1.nonneg _) (Real.exp_pos _).le
      _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
  have hXLogHouse : ArithmeticCore.HeightElimination.logHouse x ≤ L := ArithmeticCore.F.logHouse_le_of_places_le x L hLBound hwx
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (L / m) := fun w => by
    have h1 : w (u : F) ^ m ≤ Real.exp (L / m) ^ m := by
      rw [← map_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
      refine (hPlaceBound9 w).trans (Real.exp_le_exp.2 ?_)
      linarith [Real.log_nonneg (le_max_left 1 (w t))]
    exact (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 h1
  have hHeightUpper2 : ArithmeticCore.HeightElimination.logHouse u ≤ L / m := ArithmeticCore.F.logHouse_le_of_places_le u _ (div_nonneg hLBound hmPos.le) hwu
  have hULogHouse : (m : ℝ) * ArithmeticCore.HeightElimination.logHouse u ≤ L := by
    have := mul_le_mul_of_nonneg_left hHeightUpper2 hmPos.le
    rwa [mul_div_cancel₀ _ hm0] at this
  obtain ⟨hEstimate14, hNonneg⟩ : ∃ hEstimate14 : Ideal (𝓞 F), Ideal.span {x, u ^ m} = hEstimate14 := ⟨_, rfl⟩
  rw [hNonneg] at hLogNonneg44
  have hIdealNe : hEstimate14 ≠ ⊥ := by
    intro h0
    have : x ∈ hEstimate14 := hNonneg ▸ Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have hIdealNormNe : Ideal.absNorm hEstimate14 ≠ 0 := fun h0 => hIdealNe (Ideal.absNorm_eq_zero_iff.1 h0)
  have hIdealNormPos2 : (0 : ℝ) < Ideal.absNorm hEstimate14 := by exact_mod_cast Nat.pos_of_ne_zero hIdealNormNe
  have hLogIdealNorm : Real.log (Ideal.absNorm hEstimate14 : ℝ) ≤ 2 * m * (finrank ℚ F : ℝ) * Y := by
    have e : (finrank ℚ F : ℝ) * (L - StatementData.ht t) = 2 * m * (finrank ℚ F : ℝ) * Y := by rw [← hL]; ring
    linarith
  have hNormCastEq : (((Ideal.absNorm hEstimate14 : ℕ) : 𝓞 F) : F) = ((Ideal.absNorm hEstimate14 : ℤ) : F) := by push_cast; rfl
  have hHouseNorm2 : house ((((Ideal.absNorm hEstimate14 : ℕ) : 𝓞 F)) : F) = Ideal.absNorm hEstimate14 := by
    rw [hNormCastEq, house_intCast]; simp
  have hmem : ((Ideal.absNorm hEstimate14 : ℕ) : 𝓞 F) ∈ Ideal.span {u, x} := by
    have h1 : hEstimate14 ≤ Ideal.span {u, x} := by
      rw [← hNonneg, Ideal.span_le]
      intro z hz
      rcases hz with rfl | hz
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) m (by omega)
    exact h1 (Ideal.absNorm_mem hEstimate14)
  have hApproachValue : Y ≤ m * Y := le_mul_of_one_le_left hCCondition hm1
  have hYAux : 1 + Real.log |(discr F : ℝ)| ≤ 2 * m * Y := by linarith
  have hxh : house (x : F) ≤ Real.exp (StatementData.ht t + 2 * m * Y) :=
    (ArithmeticCore.D.IntegralRootLifting.house_le_exp_log_house x).trans (Real.exp_le_exp.2 (by linarith))
  have hEvalZero5 : house (u : F) ≤ Real.exp (StatementData.ht t + 2 * (2 * m * Y)) := by
    refine (ArithmeticCore.D.IntegralRootLifting.house_le_exp_log_house u).trans (Real.exp_le_exp.2 ?_)
    have hEstimate12 : L / m = StatementData.ht t / m + 2 * Y := by rw [← hL]; field_simp
    have hRelBound : StatementData.ht t / m ≤ StatementData.ht t := div_le_self hh hm1
    linarith
  have hDecomp3 : house (((Ideal.absNorm hEstimate14 : ℕ) : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * (2 * m * Y)) := by
    rw [hHouseNorm2, ← Real.exp_log hIdealNormPos2]
    refine Real.exp_le_exp.2 ?_
    have e : (finrank ℚ F : ℝ) * (2 * m * Y) = 2 * m * (finrank ℚ F : ℝ) * Y := by ring
    linarith
  have hAlgNormPos : (0 : ℝ) < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 hx0)
  have hMulX : Real.exp (finrank ℚ F * StatementData.ht t - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log hAlgNormPos]; exact Real.exp_le_exp.2 (by unfold ArithmeticCore.F.logNorm2 at hGramLower2; linarith)
  have hLogHeight2 : ArithmeticCore.F.logNorm2 x ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) := by
    unfold ArithmeticCore.F.logNorm2 ArithmeticCore.integerLogHeight; exact Real.log_le_log hAlgNormPos (le_max_right _ _)
  obtain ⟨u₁, secondVolume, hrel, hu₂, hu₁⟩ :=
    ArithmeticCore.D.IntegralRootLifting.exists_bounded_ideal_representation x u _ hx0 hh hYAux hxh hEvalZero5 hDecomp3 hMulX hmem
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results⟩ := factorization_terms_le_cube hTranslatedDist hm1
  have hLogNormAux : ArithmeticCore.HeightElimination.logHouse ((Ideal.absNorm hEstimate14 : ℕ) : 𝓞 F) = Real.log (Ideal.absNorm hEstimate14 : ℝ) := by
    unfold ArithmeticCore.HeightElimination.logHouse
    rw [hHouseNorm2, max_eq_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hIdealNormNe)]
  have hb1 : 2 * m * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have : 2 * (m : ℝ) ≤ 2 * m * finrank ℚ F := le_mul_of_one_le_right (by positivity) hTranslatedDist
    exact mul_le_mul_of_nonneg_right (this.trans c1) hCCondition
  have hb2 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) ≤
      (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right c2 hCCondition; linarith
  have hBBound : (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right finiteness_branch_of_auxiliary_results hCCondition; linarith
  have hProductEstimate : 2 * m * (finrank ℚ F : ℝ) * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y :=
    mul_le_mul_of_nonneg_right c1 hCCondition
  have hkBound6 : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) := by positivity
  have hKCube : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) := by positivity
  refine ⟨x, u, u₁, secondVolume, ((Ideal.absNorm hEstimate14 : ℕ) : 𝓞 F), hx, hx0, hu0, ?_, hrel.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun r : 𝓞 F => (r : F)) h0
    simp only [hNormCastEq, map_zero] at this
    exact hIdealNormNe (by exact_mod_cast this)
  · linarith
  · linarith
  · have := ArithmeticCore.D.IntegralRootLifting.log_house_le_of_house_le_exp3 u₁ (by linarith) hu₁; linarith
  · have := ArithmeticCore.D.IntegralRootLifting.log_house_le_of_house_le_exp3 secondVolume (by linarith) hu₂; linarith
  · rw [hLogNormAux]; linarith
  · linarith

end ArithmeticCore.EffectiveDiophantineBounds
