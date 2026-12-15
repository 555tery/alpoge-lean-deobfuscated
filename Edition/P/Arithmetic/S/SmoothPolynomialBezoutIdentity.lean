/- Reading edition
Uses the product rule to exclude repeated factors of smooth monic polynomials and obtains
a Bézout identity with a nonzero polynomial in the first variable.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial

namespace MonicSmoothDerivativeBezout

theorem coeff_partial_x (G : BivariateRatPolynomial) (n : ℕ) : (partialX G).coeff n = derivative (G.coeff n) := by
  unfold partialX
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, derivative_zero]

theorem partialX_mul2 (a b : BivariateRatPolynomial) : partialX (a * b) = partialX a * b + a * partialX b := by
  ext1 n
  simp only [coeff_partial_x, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem isUnit_of_sq_dvd_smooth {G H : BivariateRatPolynomial} (hG : IsSmoothPlaneCurve G) (hH : H * H ∣ G) : IsUnit H := by
  obtain ⟨p, q, r, h⟩ := hG
  obtain ⟨M, rfl⟩ := hH
  refine isUnit_of_dvd_one ?_
  rw [← h, partialX_mul2, partialX_mul2, derivative_mul, derivative_mul]
  exact ⟨p * (partialX H * M + partialX H * M + H * partialX M) + q * (derivative H * M + derivative H * M +
    H * derivative M) + r * H * M, by ring⟩

theorem squarefree_map_fraction_ring_of_smooth {G : BivariateRatPolynomial} (hm : G.Monic) (hG : IsSmoothPlaneCurve G) :
    Squarefree (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))) := by
  intro h hh
  have h0 : h ≠ 0 := by
    rintro rfl
    exact (hm.map _).ne_zero (zero_dvd_iff.1 (by simpa using hh))
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := ℚ[X]) h0
  set H := (IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) h).primPart
  have hHStep : H.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ∣ h := by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) h
    have hu : IsUnit (C (algebraMap ℚ[X] (FractionRing ℚ[X]) b)) :=
      isUnit_C.2 (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] _)).2
        (nonZeroDivisors.ne_zero hb)))
    rw [← hu.dvd_mul_left, ← smul_eq_C_mul, algebraMap_smul, ← e,
      (IsLocalization.integerNormalization _ h).eq_C_content_mul_primPart, Polynomial.map_mul]
    exact dvd_mul_left _ _
  apply isUnit_of_sq_dvd_smooth hG
  refine ((isPrimitive_primPart _).mul
    (isPrimitive_primPart _)).dvd_of_fraction_map_dvd_fraction_map (K := FractionRing ℚ[X]) ?_
  rw [Polynomial.map_mul]
  exact (mul_dvd_mul hHStep hHStep).trans hh

end MonicSmoothDerivativeBezout

theorem monic_smooth_derivative_bezout : MonicSmoothDerivativeBezout := by
  intro G hm hG
  have : CharZero (FractionRing ℚ[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  obtain ⟨a, b, e⟩ := PerfectField.separable_iff_squarefree.2 (MonicSmoothDerivativeBezout.squarefree_map_fraction_ring_of_smooth hm hG)
  obtain ⟨s, hs, hFactorEq2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) a
  obtain ⟨t, ht, hIdentity5⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) b
  refine ⟨s * t, C t * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) a,
    C s * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) b,
    mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht), ?_⟩
  apply map_injective _ (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [derivative_map] at e
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hFactorEq2, hIdentity5, map_mul]
  rw [← algebraMap_smul (FractionRing ℚ[X]) s a, ← algebraMap_smul (FractionRing ℚ[X]) t b,
    smul_eq_C_mul, smul_eq_C_mul]
  linear_combination (C (algebraMap ℚ[X] (FractionRing ℚ[X]) s) *
    C (algebraMap ℚ[X] (FractionRing ℚ[X]) t)) * e

end ArithmeticCore.Deduction2.RationalValues2
