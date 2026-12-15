/- Reading edition
Uses the different ideal, whose norm equals the absolute discriminant, to clear
denominators of trace-dual elements by a small integer obtained from ideal placement.
-/

import P.NumberFields.P.PeriodBoundStatementInterfaces

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open NumberField Module HeightElimination
open scoped nonZeroDivisors

namespace differentDenominatorOfPlacement

variable (F : Type) [Field F] [NumberField F]

abbrev differentFractionalIdeal : FractionalIdeal (𝓞 F)⁰ F :=
  (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)

lemma different_ne_zero : differentFractionalIdeal F ≠ 0 := by
  rw [differentFractionalIdeal, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  exact differentIdeal_ne_bot

lemma absNorm_different_eq_discr : ((FractionalIdeal.absNorm (differentFractionalIdeal F) : ℚ) : ℝ) = |(discr F :
    ℝ)| := by
  rw [differentFractionalIdeal, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
  simp [Nat.cast_natAbs]

lemma log_root_discriminant_nonneg : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := discr_ne_zero F
  have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  exact this

lemma exp_logRootDisc_pow_eq : Real.exp (logRootDiscriminant F) ^ finrank ℚ F = |(discr F : ℝ)| := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  rw [← Real.exp_nat_mul, logRootDiscriminant, mul_div_cancel₀ _ hd.ne', Real.exp_log hD]

lemma prod_exp_logRootDisc_eq : ∏ w : InfinitePlace F, Real.exp (logRootDiscriminant F) ^ w.mult = |(discr F : ℝ)| := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, exp_logRootDisc_pow_eq]

lemma mem_dual_of_integral_trace {x : F} (hx : ∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) :
    x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  obtain ⟨m, hm⟩ := hx y
  exact ⟨m, by rw [Algebra.traceForm_apply, hm]; simp⟩

lemma different_mul_dual_mem_one {u x : F} (hu : u ∈ differentFractionalIdeal F)
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    u * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := FractionalIdeal.mul_mem_mul hu hx
  rwa [differentFractionalIdeal, coeIdeal_differentIdeal ℤ ℚ F (𝓞 F),
    inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h

lemma house_le_of_infinite_places_le2 {x : F} {r : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ r) : house x ≤ r := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  exact h (InfinitePlace.mk φ)

lemma log_six_add_two_mul_add_two_mul_le {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    Real.log 6 + 2 * L + 2 * R ≤ 3 * (1 + L + R) := by
  have hLogSixLeThree : Real.log 6 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp 1
    calc (6 : ℝ) ≤ (1 + 1) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [mul_nonneg hL hR]

end differentDenominatorOfPlacement

open differentDenominatorOfPlacement in
theorem different_denominator_holds : differentDenominatorOfPlacement := by
  intro hB F _ _
  set N : InfinitePlace F → ℝ := fun _ => Real.exp (logRootDiscriminant F)
  obtain ⟨u, hu, hw⟩ := hB F (differentFractionalIdeal F) N (different_ne_zero F) (fun _ => Real.exp_pos _)
    (by rw [absNorm_different_eq_discr, prod_exp_logRootDisc_eq])
  obtain ⟨δ, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr finrank_pos
  have hR := log_root_discriminant_nonneg F
  have hμ : 0 < idealApproximationConstant F * Real.exp (logRootDiscriminant F) := by
    unfold idealApproximationConstant; positivity
  refine ⟨δ, ?_, ?_, fun x hx => ?_⟩
  · rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have := (hw w).1
    simp only [N, map_zero] at this
    linarith
  · have hh : house ((δ : 𝓞 F) : F) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscriminant F) := by
      apply house_le_of_infinite_places_le2 F fun w => (hw w).2.trans (le_of_eq ?_)
      simp only [N, idealApproximationConstant]
      rw [show 2 * logRootDiscriminant F = logRootDiscriminant F + logRootDiscriminant F by ring, Real.exp_add]
      ring
    have h1 : (1 : ℝ) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscriminant F) := by
      have := Real.one_le_exp (by linarith : 0 ≤ 2 * logRootDiscriminant F)
      nlinarith
    calc logHouse δ ≤ Real.log (6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscriminant F)) :=
          Real.log_le_log (by positivity) (max_le h1 hh)
      _ = Real.log 6 + 2 * Real.log (finrank ℚ F) + 2 * logRootDiscriminant F := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_exp]
          push_cast; ring
      _ ≤ 3 * fieldConstant2 F := log_six_add_two_mul_add_two_mul_le (Real.log_nonneg hd) hR
  · exact (FractionalIdeal.mem_one_iff _).mp (different_mul_dual_mem_one F hu (mem_dual_of_integral_trace F hx))
