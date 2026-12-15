/- Reading edition
Proves the image scaling step by extracting a nonnegative valuation-like function and unit
data from section value hypotheses and comparing scaled values at a field point.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



theorem image_scaling_step : ImageScalingStep := by
  intro _ _ hV X _ n n' c s r k _ hP E _ p a b m ha hb
  obtain ⟨φ, hφ, hPhiNonneg⟩ := (hV X E p).1
  obtain ⟨u0, ⟨hs0, i0, hiBound3⟩, ⟨hr0, hInvJNonneg, hj0⟩⟩ := hP (pointImage p)
  obtain ⟨ha0, u, hu⟩ := ha
  obtain ⟨hNonneg6, v, hWitness⟩ := hb
  obtain ⟨one_le_I_two, hi1⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; exact ha0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  obtain ⟨hFirstCond, hj1⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; exact hNonneg6 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have diagonal_unit_invariance : ∀ f z, HasValueAt p f z → z ≠ 0 → IsUnitAt2 (pointImage p) f := by
    intro f z hf hz
    obtain ⟨h, rfl⟩ := (hφ f z).1 hf
    exact (hPhiNonneg ⟨f, h⟩).1 hz
  have hMemLocalRing : ∀ f z, HasValueAt p f z → f ∈ localRing2 (pointImage p) := fun f z hf => ((hφ f z).1 hf).1
  have hNeg := diagonal_unit_invariance _ _ (hu one_le_I_two) hi1
  have halfSupportIntegral := diagonal_unit_invariance _ _ (hWitness hFirstCond) hj1
  have hu0 : u0 ≠ 0 := left_ne_zero_of_mul hiBound3.1
  have hSiNe : s i0 ≠ 0 := right_ne_zero_of_mul hiBound3.1
  have hHeightBound : c (pointImage p) ^ k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj0.1)
  have hRj : r hInvJNonneg ≠ 0 := right_ne_zero_of_mul hj0.1
  have huAux : u ≠ 0 := left_ne_zero_of_mul hNeg.1
  have hSjNe : s one_le_I_two ≠ 0 := right_ne_zero_of_mul hNeg.1
  have hvSpec : v ≠ 0 := left_ne_zero_of_mul halfSupportIntegral.1
  have hRiNe : r hFirstCond ≠ 0 := right_ne_zero_of_mul halfSupportIntegral.1
  set w := u * c (pointImage p) ^ k / v with hw
  have hw1 : w = (u * s i0) * (u0 * s i0)⁻¹ * (u0 * c (pointImage p) ^ k * r hFirstCond) * (v * r hFirstCond)⁻¹ := by
    rw [hw]; field_simp
  have hWeightAux4 : w⁻¹ = (v * r hInvJNonneg) * (u0 * c (pointImage p) ^ k * r hInvJNonneg)⁻¹ * (u0 * s one_le_I_two) * (u * s one_le_I_two)⁻¹ := by
    rw [hw]; field_simp
  have hW6 : w ∈ localRing2 (pointImage p) := by
    rw [hw1]
    exact mul_mem (mul_mem (mul_mem (hMemLocalRing _ _ (hu i0)) hiBound3.2.2) (hr0 hFirstCond)) halfSupportIntegral.2.2
  have hwI : w⁻¹ ∈ localRing2 (pointImage p) := by
    rw [hWeightAux4]
    exact mul_mem (mul_mem (mul_mem (hMemLocalRing _ _ (hWitness hInvJNonneg)) hj0.2.2) (hs0 one_le_I_two)) hNeg.2.2
  have hUnitAt : IsUnitAt2 (pointImage p) w := ⟨div_ne_zero (mul_ne_zero huAux hHeightBound) hvSpec, hW6, hwI⟩
  have hω : φ ⟨w, hW6⟩ ≠ 0 := (hPhiNonneg ⟨w, hW6⟩).2 hUnitAt
  refine ⟨(φ ⟨w, hW6⟩ ^ m)⁻¹, inv_ne_zero (pow_ne_zero _ hω), ?_⟩
  intro η G α G' i j hrel hG hα
  obtain ⟨hGBound4, rfl⟩ := (hφ _ _).1 hG
  obtain ⟨hAlphaReal, rfl⟩ := (hφ _ _).1 hα
  obtain ⟨haReal, hae⟩ := (hφ _ _).1 (hu i)
  obtain ⟨hbAux2, hbe⟩ := (hφ _ _).1 (hWitness j)
  rw [← hae, ← hbe]
  have hPowBound8 : (c (pointImage p) ^ k) ^ m * (η / c (pointImage p) ^ m) ^ k = η ^ k := by
    rcases eq_or_ne (c (pointImage p)) 0 with h0 | h0
    · have hk : k = 0 := by
        by_contra hk; exact hHeightBound (by simp [h0, hk])
      subst hk; simp
    · rw [div_pow, ← pow_mul, ← pow_mul, mul_comm m k]
      field_simp
  have auxiliaryBlockCompatibility : (u * s i) ^ m = w ^ m * ((v * r j) ^ m * (η / c (pointImage p) ^ m) ^ k * G) := by
    have hwv : w * v = u * c (pointImage p) ^ k := by rw [hw]; field_simp
    calc (u * s i) ^ m = u ^ m * (G * r j ^ m * η ^ k) := by rw [mul_pow, hrel]
      _ = u ^ m * r j ^ m * ((c (pointImage p) ^ k) ^ m * (η / c (pointImage p) ^ m) ^ k) * G := by
          rw [hPowBound8]; ring
      _ = (w * v) ^ m * r j ^ m * (η / c (pointImage p) ^ m) ^ k * G := by
          rw [hwv]; ring
      _ = _ := by ring
  have hsub : (⟨(u * s i) ^ m, pow_mem haReal m⟩ : localRing2 (pointImage p)) =
      ⟨w, hW6⟩ ^ m * (⟨v * r j, hbAux2⟩ ^ m * ⟨η / c (pointImage p) ^ m, hAlphaReal⟩ ^ k * ⟨G, hGBound4⟩) :=
    Subtype.ext (by simpa using auxiliaryBlockCompatibility)
  have hMapEq12 := congrArg φ hsub
  simp only [map_mul, map_pow] at hMapEq12
  have hMap3 : φ ⟨(u * s i) ^ m, pow_mem haReal m⟩ = φ ⟨u * s i, haReal⟩ ^ m := by
    rw [← map_pow]; rfl
  rw [hMap3] at hMapEq12
  rw [hMapEq12]
  field_simp

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
