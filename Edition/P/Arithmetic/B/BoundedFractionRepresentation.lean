/- Reading edition
Combines Minkowski elements, the height norm formula and log house closure to write an
element with bounded archimedean sizes as a/c with integral a, c of controlled log house
and norm.
-/

import P.Arithmetic.A.AbcHeightStatementsAndReductions

noncomputable section
namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination

section
variable {F : Type} [Field F] [NumberField F]

lemma lD_nonneg2 : 0 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold onePlusLogAbsDiscriminant
  linarith

lemma logHouse_le_of_places_le (x : 𝓞 F) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : logHouse x ≤ s := by
  have h1 : house (x : F) ≤ Real.exp s := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos s).le).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have h2 := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h2
  unfold logHouse
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs) h1

lemma log_absNorm_nonneg (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm I : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

end

theorem bounded_fraction_representation : FractionRepresentationReduction := by
  unfold FractionRepresentationReduction BoundedFractionRepresentation2
  intro hApproximation hFractionRing hCApplied F _ _ X B hB hX
  have hdPos : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have hdNeZero : (finrank ℚ F : ℝ) ≠ 0 := hdPos.ne'
  obtain ⟨a', c', hcNonZeroDiv, hDivEq⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hcNonZeroDiv
  have hDivEqX : (a' : F) / (c' : F) = X := hDivEq
  have hcFNeZero : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have haEq : (a' : F) = X * c' := by rw [← hDivEqX]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, hSpanEq⟩ := (Ideal.dvd_iff_le).2 hle
  have hSpanNeBot : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJNe : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at hSpanEq; exact hSpanNeBot hSpanEq
  have hPairNeBot : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hSpanEq; exact hSpanNeBot hSpanEq
  have hMulIntegral : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = X * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [hSpanEq]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ hcFNeZero
    rw [hz', haEq]; ring
  have hNormJPos : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJNe (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hNormPairPos : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => hPairNeBot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have hLNonneg : 0 ≤ L := hL ▸ log_absNorm_nonneg J hJNe
  have hExpL : Real.exp L = (Ideal.absNorm J : ℝ) := by rw [← hL, Real.exp_log hNormJPos]
  have hnorm : logNorm2 c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [hSpanEq, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold logNorm2
    rw [← hL, ← Real.log_mul hNormPairPos.ne' hNormJPos.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ (finrank ℚ F : ℝ) * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = (finrank ℚ F : ℝ) * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hHeightEq := hFractionRing F a' c' hc0
  rw [hDivEqX, hS, hnorm] at hHeightEq
  have hHeightMul : (finrank ℚ F : ℝ) * StatementData.ht X = L + S := by linarith
  have hLDivLe : L / (finrank ℚ F : ℝ) ≤ StatementData.ht X := by
    rw [div_le_iff₀ hdPos, mul_comm]; linarith
  have hMulDiv : (finrank ℚ F : ℝ) * (L / (finrank ℚ F : ℝ)) = L := by field_simp
  obtain ⟨c, hcMem, hcNeZero2, hcBound⟩ := hApproximation F J hJNe (fun _ => Real.exp (L / (finrank ℚ F : ℝ)))
    (fun _ => Real.exp_pos _) (by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, hMulDiv, hExpL])
  obtain ⟨a, ha⟩ := hMulIntegral c hcMem
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hcNeZero2
  have hSumNonneg : 0 ≤ onePlusLogAbsDiscriminant F + L / (finrank ℚ F : ℝ) := by
    have := lD_nonneg2 (F := F); have := div_nonneg hLNonneg hdPos.le; linarith
  have hcHeightLe : logHouse c ≤ onePlusLogAbsDiscriminant F + L / (finrank ℚ F : ℝ) := by
    refine logHouse_le_of_places_le c _ hSumNonneg fun w => ?_
    rw [Real.exp_add]; exact hcBound w
  have haHeightLe : logHouse a ≤ B + (onePlusLogAbsDiscriminant F + L / (finrank ℚ F : ℝ)) := by
    refine logHouse_le_of_places_le a _ (by linarith) fun w => ?_
    rw [ha, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (hX w) (hcBound w) (w.1.nonneg _) (Real.exp_pos _).le
  have hac : (a : F) / c = X := by rw [ha, mul_div_assoc, div_self hcF, mul_one]
  have hHeightAC := hFractionRing F a c hcNeZero2
  rw [hac, hS] at hHeightAC
  have hNormNonneg := log_absNorm_nonneg (Ideal.span {a, c}) (by
    intro h; rw [Ideal.span_eq_bot] at h; exact hcNeZero2 (h c (by simp)))
  have hneg : logHouse (-a) = logHouse a := (hCApplied F a a).2.2.1
  have hsub : logHouse (c + -a) ≤ max (logHouse c) (logHouse (-a)) + 1 := (hCApplied F c (-a)).2.1
  have hLogLe : logNorm2 c ≤ (finrank ℚ F : ℝ) * logHouse c := ((hCApplied F c c).2.2.2.2.2.1 hcNeZero2).2
  have hScaledBound7 := mul_le_mul_of_nonneg_left hcHeightLe hdPos.le
  rw [mul_add, hMulDiv] at hScaledBound7
  refine ⟨a, c, hcNeZero2, ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    rw [hneg] at hsub
    have : max (logHouse c) (logHouse a) ≤ StatementData.ht X + onePlusLogAbsDiscriminant F + B := max_le (by linarith) (by linarith)
    linarith
  · rw [mul_sub]; linarith
  · linarith
