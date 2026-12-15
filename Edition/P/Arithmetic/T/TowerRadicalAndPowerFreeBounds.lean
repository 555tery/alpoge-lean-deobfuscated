/- Reading edition
Specializes the radical and power-free estimates to an explicit tower function and obtains
computable parameters and infinitely many prime inputs with squarefree values under the
stated conditions.
-/

import P.Arithmetic.C.ConditionalRadicalAndPowerFreeBounds
import P.Arithmetic.E.ExplicitComputableTowerFunctions

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

theorem tower_radical_with_denominator : HomogeneousRadicalWithDenominator (polyRadicalConstant paramTowerBound) :=
  sieveErrorConstant_computable paramTowerBound_valid

theorem tower_binary_form_radical_bound : UniformBinaryFormRadicalBound (uniformRadicalExponent paramTowerBound) :=
  uniform_binary_form_radical_bound paramTowerBound_valid

theorem tower_power_free_count_error_bound : UniformPowerFreeCountError (powerFreeErrorConstant paramTowerBound)
    (powerFreeHeightParameter paramTowerBound) :=
  power_free_count_error_bound paramTowerBound_valid

theorem infinite_squarefree_prime_inputs {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : locallyAdmissible f) : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  infinite_primes_squarefree_eval paramTowerBound_valid hsep hr hl

theorem computable_tower_parameters :
    Computable (fun x : ℕ × ℕ × ℕ => polyRadicalConstant paramTowerBound x.1 x.2.1 x.2.2) ∧
      Computable₂ (uniformRadicalExponent paramTowerBound) ∧
      Computable (fun x : ℕ × ℕ × ℕ => powerFreeErrorConstant paramTowerBound x.1 x.2.1 x.2.2) ∧
      Computable (powerFreeHeightParameter paramTowerBound) :=
  computable_explicit_parameters computable_paramTowerBound

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
