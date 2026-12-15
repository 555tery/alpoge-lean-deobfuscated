/- Reading edition
Factors a product of uniform powers into complementary powers and uses the given inverse
identity to cancel both products.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

namespace ArithmeticCore.FixedDegree2

private theorem prod_pow_complement_mul_prod_pow {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]

theorem cancel_complementary_power_product : ComplementaryPowerCancellation := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [prod_pow_complement_mul_prod_pow F N k hk, hE, mul_one]

end ArithmeticCore.FixedDegree2
