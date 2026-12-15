/- Reading edition
Uses homogeneous scaling to show that equivalent coordinate pairs with nonzero
denominators satisfy identical local valuation tests and have equal normalized valuation
loss.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField IsDedekindDomain

namespace ProjectiveLossInvariance

theorem homogeneous_eval_scale2 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (c x y : R) : evalBinaryForm G (c * x) (c * y) = c ^ q * evalBinaryForm G x y := by
  have hPairMulEq : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    ext i; fin_cases i <;> rfl
  unfold evalBinaryForm
  rw [hPairMulEq, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hSupportSumEq : ∑ i ∈ d.support, d i = q := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hSupportSumEq]
  ring

theorem valuation_drop_iff_of_cross_mul_eq {F : Type} [Field F] [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) {a b a₁ μ : 𝓞 F} (hb : b ≠ 0) (hμ : μ ≠ 0) (h : a₁ * b = μ * a)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (evalBinaryForm G a₁ μ) < max (v.intValuation a₁) (v.intValuation μ) ^ q ↔
      v.intValuation (evalBinaryForm G a b) < max (v.intValuation a) (v.intValuation b) ^ q := by
  have hScaledValuesEq : b ^ q * evalBinaryForm G a₁ μ = μ ^ q * evalBinaryForm G a b := by
    rw [← homogeneous_eval_scale2 hG, ← homogeneous_eval_scale2 hG, mul_comm b a₁, h, mul_comm b μ]
  have e1 : v.intValuation b ^ q * v.intValuation (evalBinaryForm G a₁ μ) =
      v.intValuation μ ^ q * v.intValuation (evalBinaryForm G a b) := by
    simpa only [map_mul, map_pow] using congrArg v.intValuation hScaledValuesEq
  have e2 : v.intValuation b * max (v.intValuation a₁) (v.intValuation μ) =
      v.intValuation μ * max (v.intValuation a) (v.intValuation b) := by
    rw [← max_mul_mul_left, ← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm b a₁, h,
      mul_comm b μ]
  have pb : 0 < v.intValuation b ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hb))
  have hValuationPowPos : 0 < v.intValuation μ ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hμ))
  rw [← mul_lt_mul_iff_right₀ pb, e1, ← mul_pow, e2, mul_pow, mul_lt_mul_iff_right₀ hValuationPowPos]

end ProjectiveLossInvariance

theorem loss_eq_of_cross_mul_eq : ProjectiveLossInvariance := by
  intro F _ _ q G a b a₁ μ hG hb hμ h
  unfold normalizedValuationLoss
  congr 1
  refine finsum_congr fun v => ?_
  rw [propext (ProjectiveLossInvariance.valuation_drop_iff_of_cross_mul_eq hG hb hμ h v)]

end ArithmeticCore.Gadget
