/- Reading edition
Combines a squarefree modulus root count estimate with a bound on powers of the number of
distinct prime factors to obtain a power bound in the modulus parameter.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

theorem root_count_le_of_prime_factor_bound (hR : SquarefreeModulusRootCountBound) (hO : OmegaPowerBound) :
    RootCountHundredthPowerBound := by
  intro f H k hsep hdeg hH hk d hd
  have hBasicBound : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd.ne_zero
  have hρ : (rootCountMod2 f (d ^ k) : ℝ) ≤
      (rootCountFactor f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast hR f H k hsep hdeg hH hk d hd
  have hω : (f.natDegree : ℝ) ^ d.primeFactors.card ≤
      (iteratedPowerBound f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
    have h := hO f.natDegree 100 d (by norm_num) hBasicBound
    simpa only [Nat.cast_ofNat] using h
  calc (rootCountMod2 f (d ^ k) : ℝ)
      ≤ (rootCountFactor f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := hρ
    _ ≤ (rootCountFactor f.natDegree H k : ℝ) * ((iteratedPowerBound f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _)
    _ = ((rootCountFactor f.natDegree H k * iteratedPowerBound f.natDegree 100 : ℕ) : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
        push_cast; ring

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
