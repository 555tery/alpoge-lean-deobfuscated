/- Reading edition
Combines counting and sieve estimates to obtain a parameterized bound and assembles
computability proofs for four associated functions.
-/

module
public import P.Arithmetic.R.RadicalBoundReductionStatements
public import P.Arithmetic.P.PowerFreeDensityPositivityCriterion
public import P.Arithmetic.C.ComputablePowerFreeErrorDefinitions
public import P.Arithmetic.P.PowerFreeSieveEstimateDefinitions
public import P.Arithmetic.P.PolynomialRadicalInstances

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

theorem effective_bound_of_count_and_sieve (hF : PowerFreeErrorFromCountAndSieve) (hB : ExplicitPolynomialCountBound)
    (hS : ExplicitPowerFreeSieveError) {T : ℕ → ℕ → ℕ}
    (hT : squarefreeFormHeightFamily T) : UniformPowerFreeCountError (powerFreeErrorConstant T) (powerFreeHeightParameter T) := by
  intro f H k hsep hr hH hk X
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact hF polynomialCountConstant sieveErrorConstant hB hS f H k _ hsep hr hH hk hA X

theorem computable_bound_functions (hF : PowerFreeErrorConstantComputable) (hM : DerivedHeightParametersComputable)
    {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => polyRadicalConstant T x.1 x.2.1 x.2.2) ∧ Computable₂ (uniformRadicalExponent T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => powerFreeErrorConstant T x.1 x.2.1 x.2.2) ∧ Computable (powerFreeHeightParameter T) :=
  ⟨(instance_bounds_computable hT).1, (hM T hT).1, hF T hT, (hM T hT).2⟩

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
