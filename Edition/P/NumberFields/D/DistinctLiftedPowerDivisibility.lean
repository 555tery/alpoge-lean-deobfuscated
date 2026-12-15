/- Reading edition
Characterizes monomial divisibility through support exponents and uses distinct zeroth
coordinates to combine individual lifted variable power divisibilities into product
divisibility.
-/

import P.NumberFields.L.LocalWittApproximationConditions

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

namespace DistinctPowerProductDivisibility

theorem monomial_one_dvd_iff_le_support {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def zeroCoordIndex7 (r m : ℕ) (y : Constraint r) : CoordIndex (auxVarDepth r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem liftedVariable_eq_X_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r) :
    liftedVariable p K r m y = X (zeroCoordIndex7 r m y) ^ p ^ m := by
  simp only [liftedVariable, wittFrobeniusSubstitution, aeval_X, wittVariables, WittVector.coeff_mk, zeroCoordIndex7, auxVarDepth, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end DistinctPowerProductDivisibility

open DistinctPowerProductDivisibility in
theorem distinct_power_product_divisibility : DistinctPowerProductDivisibility := by
  intro p _ K _ r m n y N Q hy hQ
  have hIndexInjective : Function.Injective fun j => zeroCoordIndex7 r m (y j) := fun i j h =>
    hy (congrArg (fun v : CoordIndex (auxVarDepth r m) => v.1.1) h)
  have hPowEqMonomial : ∀ j, liftedVariable p K r m (y j) ^ N j = monomial (Finsupp.single (zeroCoordIndex7 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [liftedVariable_eq_X_pow, ← pow_mul, X_pow_eq_monomial]
  have hProdEqMonomial : (∏ j, liftedVariable p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (zeroCoordIndex7 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [hPowEqMonomial, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, hProdEqMonomial, monomial_one_dvd_iff_le_support]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, zeroCoordIndex7 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (hIndexInjective h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, hPowEqMonomial, monomial_one_dvd_iff_le_support] at hj
    simpa using hj a ha (zeroCoordIndex7 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
