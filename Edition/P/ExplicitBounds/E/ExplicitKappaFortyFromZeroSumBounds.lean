/- Reading edition
Combines a zero-sum bound, local form selection, the discriminant formula and auxiliary
hypotheses to establish the explicit constant property for κ40.
-/

import P.Roth.Z.ZeroSumFrameAndHeightSpecifications
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField

theorem explicit_kappa40_of_zero_sum_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A) (hSP : zeroSumFrameProximityBound)
    (hT : zeroSumTailHeightBounds) (h0 : sumCoordinateFormsDiscriminantIdentity) (hDegreeBounds2 :
        listHeightAndLogBounds) : UniformZeroSumRadicalBound (importedKappa40 A) := by
  intro n d t hn K _ _ hd x hsum hNormV
  obtain ⟨T, fI, fF, hfr, hN1, hMain⟩ := hSP K n hn x hsum hNormV
  obtain ⟨tPrime, hTPrime⟩ := hT K n (by omega) x hsum hNormV
  obtain ⟨_, hD0, hDiscBound, _⟩ := hDegreeBounds2 K n 0 (fun _ => 0) T
  have hFinrankPos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hHeightNonneg : 0 ≤ logRadical2 x := by rw [← hN1]; positivity
  have hDeltaEq : hhNonneg2 (sumAndCoordinateForms (K := K) n) = 1 + Real.log |(discr K : ℝ)| := h0 K n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hLogNNonneg : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hLogN : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcast : (importedKappa40 A n d t : ℝ) = (A n d ((t + 1) * (n.choose 2 + 1)) : ℝ) + 2 * n * n := by
    simp only [importedKappa40]; push_cast; ring
  rw [hcast, ← hN1]
  set t' : ℕ := (t + 1) * (n.choose 2 + 1) with ht'
  have ha0 : (0 : ℝ) ≤ (A n d t' : ℝ) := Nat.cast_nonneg _
  have hOneLeDisc : (1 : ℝ) ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
  have hChooseNonneg : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hLogDivNonneg : 0 ≤ Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ) := by positivity
  have hnn : (n : ℝ) * n ≤ (n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|) :=
    le_mul_of_one_le_right (by positivity) hOneLeDisc
  have hNLogLe : (n : ℝ) * Real.log n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hLogN (by positivity)
  have hright : 0 ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * (Real.log (placesNormProduct T) / (Module.finrank
      ℚ K : ℝ)) :=
    by positivity
  have hADiscNonneg : 0 ≤ (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hNLogNNonneg : (0 : ℝ) ≤ n * Real.log n := by positivity
  by_cases hHeightLarge : (A n d t' : ℝ) * hhNonneg2 (sumAndCoordinateForms (K :=
      K) n) < absoluteLogProjectiveHeight (fun j : Fin n => x j.succ)
  · have key := hS n d t' hn K hd x hsum hNormV hHeightLarge T fI fF hfr
    have he'0 : (0 : ℝ) ≤ 1 / ((t' : ℝ) + 1) := by positivity
    have hmono : ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * absoluteLogProjectiveHeight (fun j : Fin n => x j.succ) ≤
        ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * absoluteLogProjectiveHeight x := mul_le_mul_of_nonneg_left tPrime (by positivity)
    have hAffineLe : ((n : ℝ) + 1) * absoluteLogProjectiveHeight x - n * Real.log n ≤ ((n : ℝ) + 1 / ((t' :
        ℝ) + 1)) * absoluteLogProjectiveHeight x +
        (n.choose 2 : ℝ) * (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ)) := by linarith
    have hTPrimeGeOne : (1 : ℝ) ≤ t' := by
      have : 1 ≤ t' := by rw [ht']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hinv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) = 1 := by field_simp
    have hCancel : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) * absoluteLogProjectiveHeight x =
        absoluteLogProjectiveHeight x := by rw [hinv, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hAffineLe (by positivity : (0 : ℝ) ≤ (t' : ℝ) + 1)
    have hTHeightLe : (t' : ℝ) * absoluteLogProjectiveHeight x ≤ ((t' : ℝ) + 1) * ((n.choose 2 : ℝ) *
        (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ))) + ((t' : ℝ) + 1) * (n * Real.log n) := by
      linarith
    have hte : (t' : ℝ) * (1 / ((t : ℝ) + 1)) = (n.choose 2 : ℝ) + 1 := by
      rw [ht']; push_cast; field_simp
    have hb1 : ((t' : ℝ) + 1) * (n.choose 2 : ℝ) ≤ (t' : ℝ) * ((n.choose 2 : ℝ) + 1 / ((t : ℝ) +
        1)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb1 hLogDivNonneg
    have h3 := mul_le_mul_of_nonneg_right hTPrimeGeOne hNLogNNonneg
    have hfin : (t' : ℝ) * absoluteLogProjectiveHeight x ≤ (t' : ℝ) * (((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n)) := by
      linarith
    have hh' : absoluteLogProjectiveHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n) :=
      le_of_mul_le_mul_left hfin (by linarith)
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith
  · push_neg at hHeightLarge
    rw [hDeltaEq] at hHeightLarge
    have hn2 : (n : ℝ) ≤ n * n := le_mul_of_one_le_right (by positivity) hn1
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith

end ArithBounds.SubspaceTheorem2
