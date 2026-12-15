/- Reading edition
Proves the zero-variable ideal bound by showing that every homogeneous polynomial of
degree one in no variables vanishes.
-/

module
public import P.Arithmetic.H.HomogeneousIdealEliminationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

open MvPolynomial

private lemma eq_zero_of_homogeneous_one_fin_zero {K : Type} [Field K] {g : MvPolynomial (Fin 0) K}
    (hg : g.IsHomogeneous 1) : g = 0 := by
  by_contra hNonzero
  have h := hg.totalDegree hNonzero
  rw [eq_C_of_isEmpty g, totalDegree_C] at h
  exact absurd h (by decide)

theorem zero_variable_ideal_bound : ZeroVariableIdealBound := by
  intro m ι K _ _ _ f _ _ g hg
  rw [eq_zero_of_homogeneous_one_fin_zero hg]
  exact Ideal.zero_mem _

end ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
