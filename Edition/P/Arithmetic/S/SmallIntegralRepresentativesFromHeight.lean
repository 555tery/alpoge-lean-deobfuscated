/- Reading edition
Combines approximation and height pairing hypotheses with ideal norm formulas and weighted
products over infinite places to obtain small integral representatives.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

section
variable {F : Type} [Field F] [NumberField F]

private lemma absNorm_span_eq_prod_infinite (x : 𝓞 F) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs, Int.cast_abs]

private lemma absNorm_pos_of_ne_bot (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < (Ideal.absNorm I : ℝ) := by
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

private lemma prod_exp_mult_eq_exp_finrank_mul (s : ℝ) :
    ∏ w : InfinitePlace F, Real.exp s ^ w.mult = Real.exp (finrank ℚ F * s) := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]

private lemma sum_mult_mul_const_eq_finrank_mul2 (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

private lemma prod_pow_mult_eq_exp_sum_log (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 < f w) :
    ∏ w : InfinitePlace F, f w ^ w.mult =
      Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (f w)) := by
  rw [← Real.exp_log (Finset.prod_pos fun w _ => pow_pos (hf w) _),
    Real.log_prod fun w _ => (pow_pos (hf w) _).ne']
  simp_rw [Real.log_pow]

end

theorem small_representatives_from_height : SmallRepresentativesFromHeight := by
  unfold SmallRepresentativesFromHeight SmallIntegralRepresentatives
  intro hApproximation4 hPairing2 F _ _ a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hwb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => InfinitePlace.pos_iff.2 hbF
  have hMPos : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) :=
    fun w => lt_of_lt_of_le (hwb w) (le_max_right _ _)
  obtain ⟨I, hI⟩ := (Ideal.dvd_iff_le).2
    (Ideal.span_mono (by simp) : Ideal.span {b} ≤ Ideal.span {a, b})
  have hSpanBNeBot : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hNeTop3 : I ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hI; exact hSpanBNeBot hI
  have hJNe : Ideal.span {a, b} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hI; exact hSpanBNeBot hI
  have hEnergy2 : ∀ y ∈ I, ∃ z : 𝓞 F, z * b = y * a := by
    intro y hy
    have hmem : a * y ∈ Ideal.span {b} := by
      rw [hI]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨z, by rw [hz, mul_comm]⟩
  have hJNormPos := absNorm_pos_of_ne_bot _ hJNe
  have hnorm : (Ideal.absNorm I : ℝ) * Ideal.absNorm (Ideal.span {a, b}) =
      ∏ w : InfinitePlace F, w (b : F) ^ w.mult := by
    rw [← absNorm_span_eq_prod_infinite, hI, map_mul, Nat.cast_mul, mul_comm]
  have hP := hPairing2 F a b hb
  have hProdMax2 : ∏ w : InfinitePlace F, max (w (a : F)) (w (b : F)) ^ w.mult =
      Real.exp (finrank ℚ F * StatementData.ht ((a : F) / b)) * Ideal.absNorm (Ideal.span {a, b}) := by
    rw [prod_pow_mult_eq_exp_sum_log _ hMPos, ← hP, Real.exp_add, Real.exp_log hJNormPos]
  set t : InfinitePlace F → ℝ := fun w =>
    w (b : F) * Real.exp (StatementData.ht ((a : F) / b)) / max (w (a : F)) (w (b : F)) with ht
  have htPos : ∀ w, 0 < t w := fun w => div_pos (mul_pos (hwb w) (Real.exp_pos _)) (hMPos w)
  have hProdBound : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult := by
    apply le_of_eq
    simp only [ht, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [prod_exp_mult_eq_exp_finrank_mul, hProdMax2, ← hnorm]
    have := (Real.exp_pos (finrank ℚ F * StatementData.ht ((a : F) / b))).ne'
    field_simp
  obtain ⟨μ, hMuSpec2, hμ0, hMu⟩ := hApproximation4 F I hNeTop3 t htPos hProdBound
  obtain ⟨a₁, ha₁⟩ := hEnergy2 μ hMuSpec2
  have hMuCastNeZero : (μ : F) ≠ 0 := by exact_mod_cast hμ0
  have hPlacePos4 : ∀ w : InfinitePlace F, 0 < w (μ : F) := fun w => InfinitePlace.pos_iff.2 hMuCastNeZero
  have hKey2 : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F := by
    intro w
    have hmul : w (a₁ : F) * w (b : F) = w (μ : F) * w (a : F) := by
      have := congrArg (fun x : 𝓞 F => w (x : F)) ha₁
      simpa using this
    have hMaxMul : max (w (a₁ : F)) (w (μ : F)) * w (b : F) =
        w (μ : F) * max (w (a : F)) (w (b : F)) := by
      rw [max_mul_of_nonneg _ _ (hwb w).le, mul_max_of_nonneg _ _ (hPlacePos4 w).le, hmul]
    have key : max (w (a₁ : F)) (w (μ : F)) * w (b : F) ≤
        Real.exp (StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F) * w (b : F) := by
      rw [hMaxMul]
      calc w (μ : F) * max (w (a : F)) (w (b : F))
          ≤ Real.exp (onePlusLogAbsDiscriminant F) * t w * max (w (a : F)) (w (b : F)) :=
            mul_le_mul_of_nonneg_right (hMu w) (hMPos w).le
        _ = Real.exp (StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F) * w (b : F) := by
            have := (hMPos w).ne'
            simp only [ht, Real.exp_add]
            field_simp
    have hle := le_of_mul_le_mul_right key (hwb w)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le (hPlacePos4 w) (le_max_right _ _))]
    exact hle
  refine ⟨a₁, μ, hμ0, ha₁, hKey2, ?_⟩
  have hq : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff hMuCastNeZero hbF]
    have : (a₁ : F) * b = μ * a := by exact_mod_cast ha₁
    rw [this, mul_comm]
  have hP2 := hPairing2 F a₁ μ hμ0
  rw [hq] at hP2
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      finrank ℚ F * (StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F) := by
    rw [← sum_mult_mul_const_eq_finrank_mul2]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hKey2 w) (Nat.cast_nonneg _)
  linarith

end ArithmeticCore.Gadget
