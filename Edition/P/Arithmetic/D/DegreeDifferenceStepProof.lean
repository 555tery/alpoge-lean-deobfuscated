/- Reading edition
Proves the degree difference step by comparing average log covolumes of nested subspaces
using finite dimensionality and unit subobject bases.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

namespace ArithmeticCore.ValuedFunctionFields

open Module

theorem degree_difference_step : DegreeDifferenceStep := by
  intro _ hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W hν hν'
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, homogeneous_eq_span_variable_pow⟩ := linearIndependent_and_span_base W
  have hNu2 : HasGaloisOrthonormalBasis ν (Submodule.span Ω (Set.range (base_proof W))) := by rw [homogeneous_eq_span_variable_pow]; exact hν
  have hNuPrime2 : HasGaloisOrthonormalBasis ν' (Submodule.span Ω (Set.range (base_proof W))) := by rw [homogeneous_eq_span_variable_pow]; exact hν'
  have h1 := hB L Ω t hb V V' V'' ν (finrank Ω W) (base_proof W) hNu2 hi
  have h2 := hB L Ω t hb V V' V'' ν' (finrank Ω W) (base_proof W) hNuPrime2 hi
  have hML := hM L Ω t hb
  refine ⟨IsAdmissiblePlaceFunction.map₂ hML.both (fun x y => x - y) (by simp) h1.1 h2.1, ?_⟩
  unfold avgLogCovolume
  rw [← hML.linear2.sub2 hML.both h1.1 h2.1]
  rfl

end ArithmeticCore.ValuedFunctionFields
