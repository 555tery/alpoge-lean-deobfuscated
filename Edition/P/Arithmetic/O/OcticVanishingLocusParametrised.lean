/- Reading edition
Proves the coordinate-sum-zero octic vanishing locus with fixed last coordinate is exactly
the image of the cubic curve parametrisation, via factoring the octic through quartic
composites and fourth roots.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples
    ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace core_property_holds

theorem octic_eq_quartic_composite {R : Type} [CommRing R] (a b c d : R) :
    planeOcticForm ![a, b, c, d] = octicAuxiliaryPolynomial ((a - b) ^ 2 - 4 * (c * d)) (a * b) (c * d) := rfl

theorem plane_octic_form_smul2 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    planeOcticForm (c • u) = c ^ 8 * planeOcticForm u := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial, Pi.smul_apply, smul_eq_mul]
  ring

theorem curvePointMap_apply {R : Type} [CommRing R] (x y : R) :
    ellipticToOctic (x, y) = ![(x ^ 2 + 3 - 2 * y) ^ 2, (x ^ 2 + 3 + 2 * y) ^ 2, -2 * (x + 1) ^ 4, -32] := rfl

theorem smul_vec_four {R : Type} [CommRing R] (c a b d e : R) :
    c • ![a, b, d, e] = ![c * a, c * b, c * d, c * e] := by
  funext j
  fin_cases j <;> rfl

theorem vec_four_congr {R : Type} {a b c d a' b' c' d' : R} (h0 : a = a') (h1 : b = b') (h2 : c = c')
    (h3 : d = d') : ![a, b, c, d] = ![a', b', c', d'] := by
  rw [h0, h1, h2, h3]

def crossOcticPoly {R : Type} [CommRing R] (X : R) : R :=
  2 * X ^ 8 - 224 * X ^ 6 + 2240 * X ^ 4 - 3584 * X ^ 2 + 512

theorem octic_auxiliary_poly_factorization {R : Type} [CommRing R] (X p : R) :
    octicAuxiliaryPolynomial (4 * ((X ^ 4 - 16) ^ 2 - p)) p (64 * X ^ 4) =
      256 * (p - (X - 2) ^ 8) * (p - (X + 2) ^ 8) * (p ^ 2 - p * crossOcticPoly X + (X ^ 2 + 4) ^ 8) := by
  unfold octicAuxiliaryPolynomial crossOcticPoly
  ring

theorem conjugate_factor_product {R : Type} [CommRing R] (X p i : R) (hi : i ^ 2 = -1) :
    (p - (i * X - 2) ^ 8) * (p - (i * X + 2) ^ 8) = p ^ 2 - p * crossOcticPoly X + (X ^ 2 + 4) ^ 8 := by
  unfold crossOcticPoly
  linear_combination (X ^ 16 * i ^ 14 - X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10
    + 2 * X ^ 8 * p - 17920 * X ^ 8 - 224 * X ^ 6 * p - 57344 * X ^ 6 + 2240 * X ^ 4 * p
    - 114688 * X ^ 4 - 3584 * X ^ 2 * p - 131072 * X ^ 2 + i ^ 12 * (-X ^ 16 - 32 * X ^ 14)
    + i ^ 10 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12)
    + i ^ 8 * (-X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10)
    + i ^ 6 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12 + 3584 * X ^ 10 - 2 * X ^ 8 * p
      + 17920 * X ^ 8)
    + i ^ 4 * (-X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10 + 2 * X ^ 8 * p
      - 17920 * X ^ 8 - 224 * X ^ 6 * p - 57344 * X ^ 6)
    + i ^ 2 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12 + 3584 * X ^ 10 - 2 * X ^ 8 * p
      + 17920 * X ^ 8 + 224 * X ^ 6 * p + 57344 * X ^ 6 - 2240 * X ^ 4 * p
      + 114688 * X ^ 4)) * hi

theorem exists_fourth_root_of_vanishing {K : Type} [Field K] [CharZero K] (m p t X i : K) (h : octicAuxiliaryPolynomial m p t = 0)
    (hm : m = 4 * ((X ^ 4 - 16) ^ 2 - p)) (ht : t = 64 * X ^ 4) (hi : i ^ 2 = -1) :
    ∃ W : K, W ^ 4 = X ^ 4 ∧ p = (W - 2) ^ 8 := by
  subst hm ht
  rw [octic_auxiliary_poly_factorization, ← conjugate_factor_product X p i hi] at h
  have hTwoPowEight : (256 : K) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, hTwoPowEight, false_or] at h
  rcases h with (h | h) | h | h
  · exact ⟨X, rfl, h⟩
  · exact ⟨-X, by ring, by rw [h]; ring⟩
  · exact ⟨i * X, by linear_combination X ^ 4 * (i ^ 2 - 1) * hi, h⟩
  · exact ⟨-(i * X), by linear_combination X ^ 4 * (i ^ 2 - 1) * hi, by rw [h]; ring⟩

theorem exists_curve_point_of_vanishing {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 4 → K)
    (hs : ∑ i, v i = 0) (h3 : v 3 = -32) (ho : planeOcticForm v = 0) : ∃ P ∈ hScale11 K, v = ellipticToOctic P := by
  obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (-v 2 / 2) (by norm_num : 0 < 4)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
  rw [Fin.sum_univ_four] at hs
  have h2 : v 2 = -2 * X ^ 4 := by rw [hX]; ring
  have h1 : v 1 = 32 + 2 * X ^ 4 - v 0 := by linear_combination hs - h2 - h3
  have hWitness : v = ![v 0, 32 + 2 * X ^ 4 - v 0, -2 * X ^ 4, -32] := by
    rw [← h1, ← h2, ← h3]
    funext j
    fin_cases j <;> rfl
  rw [hWitness, octic_eq_quartic_composite] at ho
  obtain ⟨W, hW, hp⟩ := exists_fourth_root_of_vanishing _ _ _ X i ho (by ring) (by ring) hi
  obtain ⟨x, rfl⟩ : ∃ x, W = x + 1 := ⟨W - 1, by ring⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + x + 2) (by norm_num : 0 < 2)
  have hsum : (x ^ 2 + 3 - 2 * y) ^ 2 + (x ^ 2 + 3 + 2 * y) ^ 2 = 32 + 2 * X ^ 4 := by
    rw [← hW]
    linear_combination 8 * hy
  have hProdBound : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x + 1 - 2) ^ 8 := by
    linear_combination (-4 * ((x ^ 2 + 3) ^ 2 - 4 * y ^ 2 + (x - 1) ^ 4)) * hy
  have hq : (v 0 - (x ^ 2 + 3 - 2 * y) ^ 2) * (v 0 - (x ^ 2 + 3 + 2 * y) ^ 2) = 0 := by
    linear_combination (-v 0) * hsum + hProdBound - hp
  rw [hWitness]
  rcases mul_eq_zero.1 hq with h | h
  · refine ⟨(x, y), hy, ?_⟩
    rw [curvePointMap_apply]
    exact vec_four_congr (by linear_combination h) (by linear_combination -hsum - h) (by rw [← hW]) rfl
  · refine ⟨(x, -y), by show (-y) ^ 2 = x ^ 3 + x + 2; rw [neg_sq]; exact hy, ?_⟩
    rw [curvePointMap_apply]
    exact vec_four_congr (by linear_combination h) (by linear_combination -hsum - h) (by rw [← hW]) rfl

end core_property_holds

theorem core_property_holds : IsRightInvertible := by
  intro K _ _ _ u
  constructor
  · rintro ⟨hs, ho⟩
    by_cases h3 : u 3 = 0
    · have hWitness : u = ![u 0, u 1, u 2, 0] := by
        rw [← h3]
        funext j
        fin_cases j <;> rfl
      rw [Fin.sum_univ_four, h3] at hs
      rw [hWitness, core_property_holds.octic_eq_quartic_composite] at ho
      have hAuxBound : (u 0 - u 1) ^ 8 = 0 := by rw [← ho]; unfold octicAuxiliaryPolynomial; ring
      have hPair2 : u 0 - u 1 = 0 := pow_eq_zero_iff (by norm_num) |>.1 hAuxBound
      refine ⟨u 0, Or.inl ?_⟩
      conv_lhs => rw [hWitness]
      rw [core_property_holds.smul_vec_four]
      exact core_property_holds.vec_four_congr (by ring) (by linear_combination -hPair2)
        (by linear_combination hs + hPair2) (by ring)
    · obtain ⟨c, hcDef⟩ : ∃ c : K, c = -u 3 / 32 := ⟨_, rfl⟩
      have hc : c ≠ 0 := by
        intro h
        rw [hcDef] at h
        apply h3
        linear_combination -32 * h
      have hVal : (c⁻¹ • u) 3 = -32 := by
        show c⁻¹ * u 3 = -32
        rw [inv_mul_eq_iff_eq_mul₀ hc, hcDef]
        ring
      have hvs : ∑ i, (c⁻¹ • u) i = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs, mul_zero]
      have hvo : planeOcticForm (c⁻¹ • u) = 0 := by rw [core_property_holds.plane_octic_form_smul2, ho, mul_zero]
      obtain ⟨P, hP, symplecticPoly⟩ := core_property_holds.exists_curve_point_of_vanishing _ hvs hVal hvo
      refine ⟨c, Or.inr ⟨P, hP, ?_⟩⟩
      rw [← symplecticPoly, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨c, h | ⟨⟨x, y⟩, hP, h⟩⟩ <;> subst h
    · constructor
      · rw [Fin.sum_univ_four]
        show c * 1 + c * 1 + c * (-2) + c * 0 = 0
        ring
      · rw [core_property_holds.plane_octic_form_smul2, core_property_holds.octic_eq_quartic_composite]
        unfold octicAuxiliaryPolynomial
        ring
    · have hy : y ^ 2 = x ^ 3 + x + 2 := hP
      constructor
      · rw [Fin.sum_univ_four, core_property_holds.curvePointMap_apply]
        show c * (x ^ 2 + 3 - 2 * y) ^ 2 + c * (x ^ 2 + 3 + 2 * y) ^ 2 + c * (-2 * (x + 1) ^ 4)
          + c * (-32) = 0
        linear_combination (8 * c) * hy
      · rw [core_property_holds.plane_octic_form_smul2, core_property_holds.curvePointMap_apply,
          core_property_holds.octic_eq_quartic_composite]
        have hz : octicAuxiliaryPolynomial (4 * (((x + 1) ^ 4 - 16) ^ 2 - (x + 1 - 2) ^ 8)) ((x + 1 - 2) ^ 8)
            (64 * (x + 1) ^ 4) = 0 := by
          rw [core_property_holds.octic_auxiliary_poly_factorization]
          simp only [sub_self, mul_zero, zero_mul]
        have hm : ((x ^ 2 + 3 - 2 * y) ^ 2 - (x ^ 2 + 3 + 2 * y) ^ 2) ^ 2 -
            4 * (-2 * (x + 1) ^ 4 * -32) = 4 * (((x + 1) ^ 4 - 16) ^ 2 - (x + 1 - 2) ^ 8) := by
          linear_combination 64 * (x ^ 2 + 3) ^ 2 * hy
        have hp : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x + 1 - 2) ^ 8 := by
          linear_combination (-4 * ((x ^ 2 + 3) ^ 2 - 4 * y ^ 2 + (x - 1) ^ 4)) * hy
        have ht : -2 * (x + 1) ^ 4 * -32 = 64 * (x + 1) ^ 4 := by ring
        rw [hm, hp, ht, hz, mul_zero]

end ArithmeticCore.PlaneOctic2
