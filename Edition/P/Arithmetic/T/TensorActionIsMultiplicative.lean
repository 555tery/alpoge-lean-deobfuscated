/- Reading edition
Proves that the triple tensor action of a matrix representation of SL2(𝔽ₚ) on functions on
𝔽ₚ³ is compatible with group multiplication, by expanding matrix products coordinatewise.
-/

module
public import P.Arithmetic.T.ThetaComponentTransformationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix
open scoped MatrixGroups

theorem tensorAction_mul : TensorActionMultiplicative := by
  intro p _ ρ g h φ
  funext x
  simp only [tensorAction, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end ArithmeticCore.ExtendedVars.RationalPlaces
