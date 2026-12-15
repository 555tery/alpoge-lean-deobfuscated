/- Reading edition
Identifies lifted variable powers as monomials and proves that removing such a factor
decreases the weight bound by its exact weight.
-/

import P.NumberFields.L.LocalWittApproximationConditionsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

namespace WeightBoundAfterFactorRemoval

abbrev baseIndex8 (r m : ℕ) (y : Constraint r) : CoordIndex (auxVarDepth r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem lifted_variable_eq_zero_coord_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r) :
    liftedVariable p K r m y = X (baseIndex8 r m y) ^ p ^ m := by
  simp [liftedVariable, wittFrobeniusSubstitution, wittVariables, auxVarDepth, baseIndex8]

theorem lifted_variable_pow_eq_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r) (N : ℕ) :
    liftedVariable p K r m y ^ N = monomial (Finsupp.single (baseIndex8 r m y) (p ^ m * N)) 1 := by
  rw [lifted_variable_eq_zero_coord_pow, ← pow_mul, X_pow_eq_monomial]

theorem indexWeight_single_base_mul (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : Constraint r) (N : ℕ) (ω : Constraint r → ℝ) :
    indexWeight p ω (Finsupp.single (baseIndex8 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
  simp only [coordWeight, auxVarDepth]
  push_cast
  field_simp
  ring

end WeightBoundAfterFactorRemoval

open WeightBoundAfterFactorRemoval in
theorem weight_bound_after_factor_removal : WeightBoundAfterFactorRemoval := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [weightAtMost, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (baseIndex8 r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, lifted_variable_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hValLe : indexWeight p ω (Finsupp.single (baseIndex8 r m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [multiIndexWeight_add, indexWeight_single_base_mul] at hValLe
  show indexWeight p ω a ≤ γ - N * ω y
  linarith

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
