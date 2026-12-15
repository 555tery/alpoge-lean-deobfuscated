/- Reading edition
Combines exceptionality monotonicity, an asymptotic coefficient rescaling lemma,
generic-frame descent, and finite-place sum nonnegativity to derive a height inequality
over number fields.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.H.HeightInequalityForms

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticModel
open NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticModel

namespace height_bound_of_generic_descent

theorem exceptional_mono {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e') :
    Exceptional2 e t → Exceptional2 e' t := fun ⟨H, h0, ⟨hd, hc⟩, hz⟩ =>
  ⟨H, h0, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem le_one_add_inv_mul_of_scaled_le {g s : ℕ} (hs : 2 * g + 3 ≤ s) {h A : ℝ} (hA : 0 ≤ A)
    (hh : (1 - 2 / ((s : ℝ) + 1)) * h ≤ A) : h ≤ (1 + 1 / ((g : ℝ) + 1)) * A := by
  have hs' : (2 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hpos : (0 : ℝ) < s - 1 := by linarith
  have e : ((s : ℝ) + 1) * ((1 - 2 / ((s : ℝ) + 1)) * h) = (s - 1) * h := by
    field_simp; ring
  have key : ((s : ℝ) - 1) * h ≤ (s + 1) * A := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hh hs1.le
  have eg : (1 + 1 / ((g : ℝ) + 1)) = (g + 2) / (g + 1) := by field_simp; ring
  rw [eg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have k1_2 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ g + 1)
  have k2 := mul_nonneg hA (by linarith : (0 : ℝ) ≤ s - 2 * g - 3)
  by_contra hc
  push Not at hc
  have hLower8 := mul_lt_mul_of_pos_left hc hpos
  nlinarith

end height_bound_of_generic_descent

theorem height_bound_of_generic_descent : UniformBoundFromDegreeForm := by
  intro hP hN G G₁ G' hG hL hD hS g d third_joint_of_generation_and_bounds F _ _ hr y hy
  have hP0 : ∀ S : Set (FinitePlace F), 0 ≤ primeSum2 S := fun S => (hP.1 F S S).1
  have hLBound : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases hN F d y hy with h0 | ⟨d', y', rfl, hy', hDegLe78, hNeZero78, hc, hle⟩
  · rw [h0]
    exact add_nonneg (mul_nonneg (by linarith) (add_nonneg (hP0 _) hLBound)) (Nat.cast_nonneg _)
  obtain ⟨s, X, hs, hsG, hFrameCond, hspec, hNotExceptional4⟩ := hD (2 * g + 3) d' F y' (by omega) hy' hDegLe78 hNeZero78
  set r := finrank ℚ F with hrDef2
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hC : G (s + r) ≤ G^[9] s := by
    have h1 : s + r ≤ G^[0 + 1] s := hG.val_add_le (x := s) (y := r) le_rfl (by simp; omega)
    exact hG.up (hG.growth_le_step h1) (by norm_num)
  unfold DegreeDependentHeightBound HeightInequalityForm at hS
  rcases hS s d' X hFrameCond F y' hy' hspec with hex | hHeightBound55
  · exact absurd (height_bound_of_generic_descent.exceptional_mono hC hex) hNotExceptional4
  rw [hc] at hHeightBound55
  beta_reduce at hHeightBound55
  rw [← hrDef2] at hHeightBound55
  set P := primeSum2 (collisionPlaces y)
  set L := Real.log |(NumberField.discr F : ℝ)|
  set C : ℝ := ((G (s + r) : ℕ) : ℝ) with hCEq
  have hConstPos2 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have key : (1 - 2 / ((s : ℝ) + 1)) * logHeight y' ≤ P + L + r * C := by
    have := mul_le_mul_of_nonneg_left hHeightBound55 hr0.le
    have e1 : (r : ℝ) * ((1 - 2 / ((s : ℝ) + 1)) * (logHeight y' / r)) =
        (1 - 2 / ((s : ℝ) + 1)) * logHeight y' := by field_simp
    have e2 : (r : ℝ) * (P / r + (L / r + C)) = P + L + r * C := by field_simp; ring
    rw [e1, e2] at this
    exact this
  have hh := height_bound_of_generic_descent.le_one_add_inv_mul_of_scaled_le hs
    (add_nonneg (add_nonneg (hP0 _) hLBound) (mul_nonneg hr0.le hConstPos2)) key
  have hEstimate20 : 2 * r * G (s + r) + r ≤ G' g := by
    have a : 2 * g + 3 ≤ G₁^[1] g := by
      have := hL.1.2 g
      have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Function.iterate_one]; nlinarith
    have b : G (s + r) ≤ G₁^[2] g := by
      have : G₁ (2 * g + 3) ≤ G₁^[2] g := by
        simpa using hL.1.1 (by simpa using a)
      exact (hC.trans hsG).trans this
    have hFlatRep : r ≤ G₁^[2] g :=
      hL.1.up (hL.1.le_growth_iterate 0 g |>.trans' (by simpa using hr)) (by norm_num)
    have two : 2 ≤ G₁^[2] g := by
      have := hL.1.add_two_le_growth (G₁^[1] g)
      have : G₁ (G₁^[1] g) = G₁^[2] g := by simp [Function.iterate_succ_apply']
      omega
    have m1 : 2 * r ≤ G₁^[3] g := hL.1.val_prod_le_add two hFlatRep
    have rho_inv_mul_rho : 2 * r * G (s + r) ≤ G₁^[4] g := hL.1.val_prod_le_add m1 (hL.1.up b (by norm_num))
    have hBound2_2 : 2 * r * G (s + r) + r ≤ G₁^[5] g := hL.1.val_add_le rho_inv_mul_rho (hL.1.up hFlatRep (by norm_num))
    exact hL.le hBound2_2 (by norm_num)
  have hGrowthBound2 : 2 * (r : ℝ) * C + r ≤ (G' g : ℝ) := by
    rw [hCEq]; exact_mod_cast hEstimate20
  have hLeOne : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hRankAux3 := mul_le_mul_of_nonneg_right hLeOne (mul_nonneg hr0.le hConstPos2)
  have hPL : 0 ≤ P + L := add_nonneg (hP0 _) hLBound
  calc diffHeight2 y ≤ logHeight y' + r := hle
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L + r * C) + r := by linarith
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L) + (G' g : ℝ) := by nlinarith

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
