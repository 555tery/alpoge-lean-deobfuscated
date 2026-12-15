/- Reading edition
Constructs integral coordinates a and c for X with controlled houses, a lower bound on the
denominator norm and an upper bound on their common ideal norm.
-/

import P.ExplicitBounds.N.NumberFieldReductionParameters
import P.ExplicitBounds.F.FractionHeightByIdealNorms
import P.ExplicitBounds.L.LogHouseAndAbsoluteNormArithmetic
import P.ExplicitBounds.I.IdealElementWithPrescribedPlaceBounds
import P.Arithmetic.H.HeightBoundEliminationSetup

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open _root_.NumberField Module

private theorem log_ideal_absNorm_nonneg {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) : 0 ≤ Real.log (Ideal.absNorm I : ℝ) :=
  Real.log_nonneg <| by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hI)

theorem exists_bounded_fraction_coordinates {F : Type} [Field F] [NumberField F] (X : F) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp B) :
    ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧ ArithmeticCore.HeightElimination.logHouse c ≤ StatementData.ht X +
        ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
      ArithmeticCore.HeightElimination.logHouse a ≤ StatementData.ht X +
          ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + B ∧
          ArithmeticCore.HeightElimination.logHouse (c - a) ≤ StatementData.ht X +
          ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + B + 1 ∧
      finrank ℚ F * (StatementData.ht X - B) ≤ logNorm2 c ∧
      Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hLDNonneg : 0 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    unfold ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant
    linarith
  obtain ⟨a', c', hc', hXFrac⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hc'
  obtain ⟨J, hIdealFactor⟩ :=
    Ideal.dvd_iff_le.2 (Ideal.span_mono (show ({c'} : Set (𝓞 F)) ⊆ {a', c'} by simp))
  have hMulNeBot : Ideal.span {a', c'} * J ≠ ⊥ := by rw [← hIdealFactor]; simpa using hc0
  have hD : Ideal.span {a', c'} ≠ ⊥ := fun h ↦ hMulNeBot (by rw [h, Ideal.bot_mul])
  have hJNeBot : J ≠ ⊥ := fun h ↦ hMulNeBot (by rw [h, Ideal.mul_bot])
  have hAbsNormJPos : (0 : ℝ) < Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hJNeBot)
  obtain ⟨L, hL⟩ : ∃ L, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have hLNonneg : 0 ≤ L := hL ▸ log_ideal_absNorm_nonneg hJNeBot
  have hFinrankDivCancel : (finrank ℚ F : ℝ) * (L / finrank ℚ F) = L := mul_div_cancel₀ _ hd.ne'
  have hs : 0 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + L / finrank ℚ F :=
      add_nonneg hLDNonneg (div_nonneg hLNonneg hd.le)
  have hnorm : logNorm2 c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    rw [logAbsNorm_eq_log_span_norm, hIdealFactor, map_mul, Nat.cast_mul, Real.log_mul _ hAbsNormJPos.ne', hL]
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 hD
  obtain ⟨S, hS⟩ : ∃ S, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ finrank ℚ F * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = finrank ℚ F * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hFracHeight := fraction_height_identity F a' c' hc0
  rw [hXFrac, hnorm, hS] at hFracHeight
  obtain ⟨c, hCMemJ, hc, hCPlaceBound⟩ := exists_ideal_element_place_bounds J hJNeBot
    (fun _ ↦ Real.exp (L / finrank ℚ F)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, hFinrankDivCancel,
        ← hL, Real.exp_log hAbsNormJPos]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = X * c := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 <| hIdealFactor ▸
      Ideal.mul_mem_mul (Ideal.subset_span (by simp) : a' ∈ Ideal.span {a', c'}) hCMemJ
    refine ⟨a, ?_⟩
    rw [← hXFrac, div_mul_eq_mul_div,
      eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc')]
    exact_mod_cast ha
  have hCHeightLe : ArithmeticCore.HeightElimination.logHouse c ≤
      ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + L / finrank ℚ F :=
    logHouse_le_of_infinitePlace_le c hs fun w ↦ by
      rw [Real.exp_add]; exact hCPlaceBound w
  have hAHeightLe : ArithmeticCore.HeightElimination.logHouse a ≤ B +
      (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + L / finrank ℚ F) :=
    logHouse_le_of_infinitePlace_le a (add_nonneg hB hs) fun w ↦ by
      rw [ha, map_mul, Real.exp_add, Real.exp_add]
      exact mul_le_mul (hX w) (hCPlaceBound w) (by positivity) (by positivity)
  have hac : (a : F) / c = X := by rw [ha, mul_div_cancel_right₀ _ (by exact_mod_cast hc)]
  have hACHeight := fraction_height_identity F a c hc
  rw [hac, hS] at hACHeight
  have hSpanLogNonneg := log_ideal_absNorm_nonneg (I := Ideal.span {a, c}) fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have hCBound := (logAbsNorm_bounds c hc).2
  have hdc := mul_le_mul_of_nonneg_left hCHeightLe hd.le
  rw [mul_add, hFinrankDivCancel] at hdc
  have hsub := logHouse_add_le c (-a)
  rw [logHouse_neg, ← sub_eq_add_neg] at hsub
  generalize L / finrank ℚ F = ℓ at *
  have hEllLeHeight : ℓ ≤ StatementData.ht X := le_of_mul_le_mul_left (by linarith) hd
  have hmax : max (ArithmeticCore.HeightElimination.logHouse c) (ArithmeticCore.HeightElimination.logHouse a) ≤
      StatementData.ht X + ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + B := max_le
      (by linarith) (by linarith)
  exact ⟨a, c, hc, ha, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ArithBounds.NumberFieldReduction2
