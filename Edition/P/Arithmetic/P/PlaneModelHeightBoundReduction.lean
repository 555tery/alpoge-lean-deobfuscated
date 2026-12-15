/- Reading edition
Combines a plane model reduction with an auxiliary hypothesis and absorbs intermediate
height estimates into bounds with doubled exponents.
-/

import P.Arithmetic.P.PlaneModelHeightReductionFramework

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

private lemma ht_nonneg4 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Real.log_nonneg (Height.one_le_mulHeight₁ x)) (Nat.cast_nonneg _)

private lemma log_abs_discriminant_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  have h' : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := Int.cast_le.mpr h
  simpa [Int.cast_abs] using h'

private lemma one_le_degree_bound_of_large_height {K : Type} [Field K] (i : K →+* AlgNumbers) {G : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hG : G.totalDegree ≤ δ) (hLargeHeight : IsIrreduciblePlaneModelOfGenusAtLeastTwo (MvPolynomial.map i G)) : 1 ≤ δ := by
  by_contra hδ
  have h0 : G.totalDegree = 0 := by omega
  have hirr := hLargeHeight.1
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, MvPolynomial.map_C] at hirr
  by_cases hc : i (G.coeff 0) = 0
  · rw [hc, map_zero] at hirr
    exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((Ne.isUnit hc).map MvPolynomial.C)

private lemma nested_height_bound_le_doubled_powers {X H L S Q c u v Y₁ Y₂ : ℝ} {e f : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (he : 208 ≤ e) (hf : 6 ≤ f) (hS : S ≤ X ^ 200 * (H + 1)) (hQ : Q ≤ 1 + S + L)
    (hYOneNonneg : 0 ≤ Y₁) (hYSpec2 : Y₁ ≤ X ^ e) (hPos29 : Y₂ ≤ X ^ f) (hc0 : 0 ≤ c) (hc : c ≤ X ^ 6)
    (hWitness : v ≤ Y₁ * Q + Y₂) (hu : u ≤ c * (H + 1 + v)) :
    u ≤ X ^ (2 * e) * (H + L + 1) + X ^ (2 * f) := by
  have hX1 : 1 ≤ X := by linarith
  set A := H + L + 1 with hA
  have hA1 : 1 ≤ A := by linarith
  have hPow200Le : 1 ≤ X ^ 200 := one_le_pow₀ hX1
  have h1 : 1 + S + L ≤ X ^ 201 * A := by
    have hS' : S ≤ X ^ 200 * A := hS.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hL' : 1 + L ≤ X ^ 200 * A := by nlinarith
    calc 1 + S + L ≤ 2 * (X ^ 200 * A) := by linarith
      _ ≤ X * (X ^ 200 * A) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ 201 * A := by ring
  have h2 : v ≤ X ^ e * (X ^ 201 * A) + X ^ f := by
    have : Y₁ * Q ≤ X ^ e * (X ^ 201 * A) :=
      calc Y₁ * Q ≤ Y₁ * (X ^ 201 * A) := mul_le_mul_of_nonneg_left (hQ.trans h1) hYOneNonneg
        _ ≤ X ^ e * (X ^ 201 * A) := mul_le_mul_of_nonneg_right hYSpec2 (by positivity)
    linarith
  have h3 : u ≤ X ^ 6 * (H + 1 + (X ^ e * (X ^ 201 * A) + X ^ f)) :=
    calc u ≤ c * (H + 1 + v) := hu
      _ ≤ c * (H + 1 + (X ^ e * (X ^ 201 * A) + X ^ f)) := mul_le_mul_of_nonneg_left (by linarith) hc0
      _ ≤ X ^ 6 * (H + 1 + (X ^ e * (X ^ 201 * A) + X ^ f)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
  have h4 : X ^ 6 * (H + 1) ≤ X ^ (e + 207) * A :=
    mul_le_mul (pow_le_pow_right₀ hX1 (by omega)) (by linarith) (by linarith) (by positivity)
  have h5 : 2 * X ^ (e + 207) ≤ X ^ (2 * e) :=
    calc 2 * X ^ (e + 207) ≤ X * X ^ (e + 207) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ (e + 208) := by ring
      _ ≤ X ^ (2 * e) := pow_le_pow_right₀ hX1 (by omega)
  have h6 : X ^ (f + 6) ≤ X ^ (2 * f) := pow_le_pow_right₀ hX1 (by omega)
  calc u ≤ X ^ 6 * (H + 1 + (X ^ e * (X ^ 201 * A) + X ^ f)) := h3
    _ = X ^ 6 * (H + 1) + X ^ (e + 207) * A + X ^ (f + 6) := by ring
    _ ≤ X ^ (2 * e) * A + X ^ (2 * f) := by nlinarith

private lemma neg_adjustedD_le_small {X H L S u : ℝ} {e f : ℕ} (hX : 1 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (he : 200 ≤ e)
    (hS : S ≤ X ^ 200 * (H + 1)) (hu : u ≤ S) : u ≤ X ^ (2 * e) * (H + L + 1) + X ^ (2 * f) := by
  have h1 : X ^ 200 * (H + 1) ≤ X ^ (2 * e) * (H + L + 1) :=
    mul_le_mul (pow_le_pow_right₀ hX (by omega)) (by linarith) (by linarith) (by positivity)
  have h2 : 0 ≤ X ^ (2 * f) := by positivity
  linarith

private lemma quadratic_base_le_power (δ N d : ℕ) (hN : N ≤ δ) :
    15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
  calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
    _ = 420 * δ ^ 10 * d := by ring
    _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 := by
      gcongr
      · norm_num
      · exact Nat.le_self_pow (by norm_num) d
    _ = (15 * δ * d) ^ 10 := by ring

theorem height_bound_of_plane_model_reduction : explicitBoundsFromPolynomialData := by
  intro hPD hCAux5 d δ K _ _ i G H hd hG hLargeHeight hH P hP j
  obtain ⟨N, hDegLeDelta, G', α, β, lam, hData6, hsum, hPeriod⟩ := hPD δ K i G H hG hLargeHeight hH
  rw [hd] at hsum hPeriod
  have hBasicBound : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ1 : 1 ≤ δ := one_le_degree_bound_of_large_height i hG hLargeHeight
  have hHNonneg : 0 ≤ H := (ht_nonneg4 _).trans (hH 0)
  have hLBound := log_abs_discriminant_nonneg K
  have hDelta16 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hBasicBound
  have hCubeLe2 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hBasicBound
  have he : 208 ≤ 10 ^ 14 * d ^ 3 :=
    calc 208 ≤ 10 ^ 14 * 1 := by norm_num
      _ ≤ 10 ^ 14 * d ^ 3 := Nat.mul_le_mul_left _ hCubeLe2
  have hf : 6 ≤ 10 ^ 39 * d ^ 3 :=
    calc 6 ≤ 10 ^ 39 * 1 := by norm_num
      _ ≤ 10 ^ 39 * d ^ 3 := Nat.mul_le_mul_left _ hCubeLe2
  rw [show 2 * 10 ^ 14 * d ^ 3 = 2 * (10 ^ 14 * d ^ 3) by ring,
    show 2 * 10 ^ 39 * d ^ 3 = 2 * (10 ^ 39 * d ^ 3) by ring]
  have hX2 : (2 : ℝ) ≤ 15 * δ * d := by nlinarith
  have hX1 : (1 : ℝ) ≤ 15 * δ * d := by linarith
  have hS : ((δ : ℝ) * d + 2) ^ 200 * (H + 1) ≤ (15 * δ * d : ℝ) ^ 200 * (H + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith) _) (by linarith)
  have hDeltaLeDeltaMulD : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hc : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) _
  rcases hPeriod P hP j with hUpper | ⟨s, t, hst, hPAux⟩
  · exact neg_adjustedD_le_small (e := 10 ^ 14 * d ^ 3) hX1 hHNonneg hLBound (by omega) hS hUpper
  · have hT := hCAux5 (28 * δ ^ 9) N d K hd G' α β lam hData6 s t hst
    have hProductNonneg : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
    have hProductLe3 : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
      exact_mod_cast quadratic_base_le_power δ N d hDegLeDelta
    have hYSpec2 : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ^ (10 ^ 13 * d ^ 3) ≤
        (15 * δ * d : ℝ) ^ (10 ^ 14 * d ^ 3) := by
      calc _ ≤ ((15 * δ * d : ℝ) ^ 10) ^ (10 ^ 13 * d ^ 3) := pow_le_pow_left₀ hProductNonneg hProductLe3 _
        _ = _ := by rw [← pow_mul, show 10 * (10 ^ 13 * d ^ 3) = 10 ^ 14 * d ^ 3 by ring]
    have hPos29 : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ^ (10 ^ 38 * d ^ 3) ≤
        (15 * δ * d : ℝ) ^ (10 ^ 39 * d ^ 3) := by
      calc _ ≤ ((15 * δ * d : ℝ) ^ 10) ^ (10 ^ 38 * d ^ 3) := pow_le_pow_left₀ hProductNonneg hProductLe3 _
        _ = _ := by rw [← pow_mul, show 10 * (10 ^ 38 * d ^ 3) = 10 ^ 39 * d ^ 3 by ring]
    generalize ((δ : ℝ) * d + 2) ^ 200 * (H + 1) = S at hsum hS
    exact nested_height_bound_le_doubled_powers hX2 hHNonneg hLBound he hf hS (by linarith only [hsum]) (pow_nonneg hProductNonneg _) hYSpec2 hPos29
      (pow_nonneg (by positivity) _) hc hT hPAux

end ArithmeticCore.PlaneModel2
