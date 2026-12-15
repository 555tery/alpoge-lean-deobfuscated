/- Reading edition
Constructs algebraic integers ζ and α with small nonzero integer product and bounds the
logarithmic houses of yζʳ and α using norm and discriminant estimates.
-/

import P.ExplicitBounds.N.NumberFieldReductionParameters
import P.ExplicitBounds.L.LogHouseAndAbsoluteNormArithmetic
import P.ExplicitBounds.I.IdealElementWithPrescribedPlaceBounds
import P.Arithmetic.H.HeightBoundEliminationSetup

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open _root_.NumberField Module

private theorem lD_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
  add_nonneg zero_le_one <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem exists_balancing_factors {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 1 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F *
        ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant
        F ∧
      ArithmeticCore.HeightElimination.logHouse (y * ζ ^ r) ≤ logNorm2 y / finrank ℚ F + r *
          ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
      ArithmeticCore.HeightElimination.logHouse α ≤ ArithmeticCore.HeightElimination.logHouse y / r + finrank ℚ F *
          ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hFProp := lD_nonneg F
  have hN := (logAbsNorm_bounds y hy).1
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨g, hg⟩ : ∃ g : InfinitePlace F → ℝ,
      ∀ w, g w = (logNorm2 y / finrank ℚ F - Real.log (w (y : F))) / r := ⟨_, fun _ ↦ rfl⟩
  have hrgEq : ∀ w, (r : ℝ) * g w = logNorm2 y / finrank ℚ F - Real.log (w (y : F)) := fun w ↦ by
    rw [hg, mul_div_assoc', mul_div_cancel_left₀ _ hr'.ne']
  have hWeightedSumZero : ∑ w, (w.mult : ℝ) * g w = 0 := by
    have : ∑ w, (w.mult : ℝ) * g w = ((∑ w : InfinitePlace F, (w.mult : ℝ)) *
        (logNorm2 y / finrank ℚ F) -
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hg]; ring
    rw [this, hm, sum_log_infinitePlace_eq_logAbsNorm y hy, mul_div_cancel₀ _ hd.ne', sub_self, zero_div]
  obtain ⟨ζ, -, hZetaNeZero, hζ⟩ := exists_ideal_element_place_bounds (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun w ↦ Real.exp (g w)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Ideal.absNorm_top, Nat.cast_one]
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, hWeightedSumZero, Real.exp_zero]
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hZetaNeZero
  have hZetaPos : ∀ w : InfinitePlace F, 0 < w (ζ : F) := fun w ↦ InfinitePlace.pos_iff.2 hζ'
  have hLogZetaLe : ∀ w, Real.log (w (ζ : F)) ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + g w := fun w ↦ by
    rw [Real.log_le_iff_le_exp (hZetaPos w), Real.exp_add]
    exact hζ w
  obtain ⟨ρ, hRhoDef⟩ : ∃ ρ : InfinitePlace F → ℝ,
      ∀ w, ρ w = Real.log (w (ζ : F)) - (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + g w) := ⟨_, fun _ ↦ rfl⟩
  have hRhoNonpos : ∀ w, ρ w ≤ 0 := fun w ↦ by
    rw [hRhoDef]
    exact sub_nonpos.2 (hLogZetaLe w)
  have hWeightedNonpos : ∀ w, (w.mult : ℝ) * ρ w ≤ 0 := fun w ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hRhoNonpos w)
  have hLogNormZetaEq : logNorm2 ζ = finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + ∑ w,
      (w.mult : ℝ) * ρ w := by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (ζ : F)) =
        w.mult * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + w.mult * g w + w.mult * ρ w :=
            fun w ↦ by rw [hRhoDef]; ring
    rw [← sum_log_infinitePlace_eq_logAbsNorm ζ hZetaNeZero, Finset.sum_congr rfl fun w _ ↦ e w,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hWeightedSumZero, ← Finset.sum_mul, hm, add_zero]
  have hWeightedSumLe : ∀ w, ∑ w', (w'.mult : ℝ) * ρ w' ≤ ρ w := fun w ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    refine add_le_of_le_of_nonpos ?_ (Finset.sum_nonpos fun w' _ ↦ hWeightedNonpos w')
    exact (mul_le_mul_of_nonpos_right InfinitePlace.one_le_mult (hRhoNonpos w)).trans_eq (one_mul _)
  have hLogNormZetaLe : logNorm2 ζ ≤ finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
    rw [hLogNormZetaEq]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun w _ ↦ hWeightedNonpos w)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = |Algebra.norm ℤ ζ| := ⟨_, rfl⟩
  have hZetaMul : ζ * α = s := by rw [mul_comm, hα, hs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hs0 : s ≠ 0 := hs ▸ abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hZetaNeZero)
  have hLogAbs : Real.log |(s : ℝ)| = logNorm2 ζ := by
    rw [hs, Int.cast_abs, abs_abs]
    rfl
  refine ⟨ζ, α, s, hs0, hZetaMul, hLogAbs ▸ hLogNormZetaLe, ?_, ?_⟩
  · refine logHouse_le_of_infinitePlace_le _ (add_nonneg (div_nonneg hN hd.le)
      (mul_nonneg hr'.le hFProp)) fun w ↦ ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    change w ((y : F) * (ζ : F) ^ r) ≤ _
    rw [map_mul, map_pow, ← Real.log_le_iff_le_exp (mul_pos hwy (pow_pos (hZetaPos w) r)),
      Real.log_mul hwy.ne' (pow_pos (hZetaPos w) r).ne', Real.log_pow]
    have h := mul_le_mul_of_nonneg_left (hLogZetaLe w) hr'.le
    rw [mul_add, hrgEq] at h
    linear_combination h
  · refine logHouse_le_of_infinitePlace_le _ (add_nonneg
      (div_nonneg (Real.log_nonneg (le_max_left _ _)) hr'.le) (mul_nonneg hd.le hFProp)) fun w ↦ ?_
    have hF : (ζ : F) * α = s := by
      rw [← map_intCast (algebraMap (𝓞 F) F), ← hZetaMul, map_mul]
    have hα' : (α : F) ≠ 0 := right_ne_zero_of_mul (hF ▸ Int.cast_ne_zero.2 hs0)
    have hAlphaPos : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hw : w (ζ : F) * w (α : F) = |(s : ℝ)| := by
      rw [← map_mul, hF, InfinitePlace.map_intCast, Int.norm_eq_abs]
    have hLogAlphaEq : Real.log (w (α : F)) = logNorm2 ζ - Real.log (w (ζ : F)) := by
      rw [← hLogAbs, ← hw, Real.log_mul (hZetaPos w).ne' hAlphaPos.ne']
      ring
    have hNegGLe : -g w ≤ ArithmeticCore.HeightElimination.logHouse y / r := by
      have h3 : -g w = (Real.log (w (y : F)) - logNorm2 y / finrank ℚ F) / r := by
        rw [hg]
        ring
      rw [h3, div_le_div_iff_of_pos_right hr']
      linear_combination log_infinitePlace_le_logHouse y hy w + div_nonneg hN hd.le
    rw [← Real.log_le_iff_le_exp hAlphaPos, hLogAlphaEq, hLogNormZetaEq]
    linear_combination hWeightedSumLe w + hNegGLe + hFProp + hRhoDef w

end ArithBounds.NumberFieldReduction2
