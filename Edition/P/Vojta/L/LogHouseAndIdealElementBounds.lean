/- Reading edition
Assembles logarithmic house estimates and establishes the existence of a nonzero ideal
element satisfying prescribed upper bounds at infinite places.
-/

import P.Vojta.I.IndependentSectionsFromPeriodBounds
import P.Arithmetic.L.LogHouseClosureProperties
import P.Arithmetic.M.MinkowskiSmallIdealElement
import P.Arithmetic.P.PowerTwistHouseBound
import P.Arithmetic.H.HeightFromNormAndFinitePlaces

noncomputable section
namespace ArithmeticCore.V.QuotientClosure
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F StatementData

theorem height_le_log_house {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ logHouse x := by
  have h := height_norm_formula F x 1 one_ne_zero
  have hSpanTop : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : logNorm2 (1 : 𝓞 F) = 0 := by simp [logNorm2]
  rw [hSpanTop, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * logHouse x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold logHouse
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (infinite_place_le_house4 w _))
  rw [← Finset.sum_mul, sum_place_mult_eq_finrank] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * logHouse x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem logHeight_norm_eq {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    integerLogHeight (Algebra.norm ℤ x) = logNorm2 x := by
  unfold integerLogHeight logNorm2
  rw [max_eq_right (LogHouse.one_le_abs_norm_of_ne_zero2 x hx)]

theorem period_height_bounds : HouseBoundsStatement := by
  intro F _ _
  refine ⟨one_le_lD, fun x y => ?_⟩
  obtain ⟨hmul, hOne, hneg, hnn, hTriangle, hnorm, -, hint⟩ := log_house_properties2 F x y
  refine ⟨hmul, hOne, hneg, hnn, hTriangle, height_le_log_house x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * logHouse (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [integerLogHeight] using this
    · rw [logHeight_norm_eq x hx]
      exact (hnorm hx).2
  · intro hx
    rw [logHeight_norm_eq x hx, sum_mult_log_place_eq_log_norm x hx]
  · intro L hL
    refine ⟨fun h w => ?_, log_house_le_of_infinite_place_le hL⟩
    have h1 : w (x : F) ≤ Real.exp (logHouse x) := by
      unfold logHouse
      rw [Real.exp_log (by positivity)]
      exact (infinite_place_le_house4 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

theorem exists_ideal_element_place_upper_bound : idealElementPlaceUpperBounds := minkowski_small_ideal_element

end ArithmeticCore.V.QuotientClosure
