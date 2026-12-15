/- Reading edition
Derives a lower bound at each infinite place from the projective height formula using
nonnegativity of the logarithmic discriminant and a weighted sum estimate.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open NumberField Module ArithmeticCore.HeightElimination

namespace PlaceLowerBoundFromHeight

theorem lD_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold onePlusLogAbsDiscriminant
  linarith

theorem le_weighted_sum_of_one_le {ι : Type} [Fintype ι] (m u : ι → ℝ) (hm : ∀ v, 1 ≤ m v) (hu : ∀ v, 0 ≤ u v) (w : ι) :
    u w ≤ ∑ v, m v * u v := by
  calc u w ≤ m w * u w := le_mul_of_one_le_left (hu w) (hm w)
    _ ≤ ∑ v, m v * u v :=
      Finset.single_le_sum (f := fun v => m v * u v)
        (fun v _ => mul_nonneg (le_trans zero_le_one (hm v)) (hu v)) (Finset.mem_univ w)

end PlaceLowerBoundFromHeight

open PlaceLowerBoundFromHeight in
theorem place_lower_bound_from_height : PlaceLowerBoundFromHeight := by
  intro hP F _ _ x y hy hInd2 w
  set h := StatementData.ht ((x : F) / y)
  set t : InfinitePlace F → ℝ := fun v => Real.log (max (v (x : F)) (v (y : F))) with ht
  have hsum := hP F x y hy
  have hN : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) := Real.log_natCast_nonneg _
  have hMultSum : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hExpansion : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + onePlusLogAbsDiscriminant F - t v) ≤ finrank ℚ F * onePlusLogAbsDiscriminant F := by
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + onePlusLogAbsDiscriminant F - t v) =
        (∑ v : InfinitePlace F, (v.mult : ℝ)) * (h + onePlusLogAbsDiscriminant F) - ∑ v : InfinitePlace F, (v.mult : ℝ) * t v := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, hMultSum]
    simp only [ht]
    linarith
  have hw := le_weighted_sum_of_one_le (fun v : InfinitePlace F => (v.mult : ℝ)) (fun v => h + onePlusLogAbsDiscriminant F - t v)
    (fun v => InfinitePlace.one_le_mult) (fun v => by simp only [ht]; linarith [hInd2 v]) w
  have hL := lD_nonneg F
  simp only [ht] at hw
  linarith

end ArithmeticCore.Gadget
