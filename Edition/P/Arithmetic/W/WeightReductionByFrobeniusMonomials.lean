/- Reading edition
Computes the weight of a power of a Frobenius lifted variable and proves that removing
this factor lowers the quotient weight bound accordingly.
-/

module
public import P.Arithmetic.W.WittPerturbationAndDivisibilityStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

namespace WeightBoundAfterFactorRemoval

abbrev zeroCoordIndex6 (r m : ℕ) (y : Constraint r) : CoordIndex (auxVarDepth r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem aux_variable_eq_X_pow2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r) :
    liftedVariable p K r m y = X (zeroCoordIndex6 r m y) ^ p ^ m := by
  simp [liftedVariable, wittFrobeniusSubstitution, wittVariables, auxVarDepth, zeroCoordIndex6]

theorem aux_variable_pow_eq_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r) (N : ℕ) :
    liftedVariable p K r m y ^ N = monomial (Finsupp.single (zeroCoordIndex6 r m y) (p ^ m * N)) 1 := by
  rw [aux_variable_eq_X_pow2, ← pow_mul, X_pow_eq_monomial]

theorem index_weight_single_pow_mul (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : Constraint r) (N : ℕ) (ω : Constraint r → ℝ) :
    indexWeight p ω (Finsupp.single (zeroCoordIndex6 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
  simp only [coordWeight, auxVarDepth]
  push_cast
  field_simp
  ring

end WeightBoundAfterFactorRemoval

open WeightBoundAfterFactorRemoval in
theorem weight_bound_of_dividing_variable_power : WeightBoundAfterFactorRemoval := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [weightAtMost, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (zeroCoordIndex6 r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, aux_variable_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hValLe : indexWeight p ω (Finsupp.single (zeroCoordIndex6 r m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [multiIndexWeight_add, index_weight_single_pow_mul] at hValLe
  show indexWeight p ω a ≤ γ - N * ω y
  linarith

end ArithmeticCore.Gadget.MonicPolynomialData
