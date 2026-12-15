/- Reading edition
Combines auxiliary polynomial and Witt factorization results to produce a nonzero vector
of bounded height orthogonal to a sufficiently large solution of the subspace inequality.
-/

import P.ExplicitBounds.S.SubspaceTheoremExplicitBoundAssembly
import P.ExplicitBounds.W.WittWeightExponentialSumComparison
import P.ExplicitBounds.W.WeightedTupleCountingByExponentialTails
import P.ExplicitBounds.H.HomogeneousWittActionAndTupleCounting
import P.ExplicitBounds.W.WittPowerFactorExtractionAndWeights
import P.ExplicitBounds.N.NilpotentBinomialWittPowerExpansion

namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryPolynomial _root_.NumberField Module

theorem explicit_split_subspace_bound : ExplicitSplitSubspaceGap :=
  subspace_statement_of_aux_and_split (aux_poly_of_tuple_counting (tuple_counting_of_exp_sum_bound tuple_exp_sum_comparison))
      (polynomial_split_of_witt_expansion witt_power_teichmuller_expansion)

theorem effective_subspace_annihilator (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (infiniteRowIndex : InfinitePlace K → Fin r → Fin R)
    (finiteRowIndex : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF :
        PlacewiseLinearIndependent L T infiniteRowIndex finiteRowIndex) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : lhs L T infiniteRowIndex finiteRowIndex x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * absoluteLogProjectiveHeight x))
    (hlt : subspaceHeightThresholdFactor r R (finrank ℚ K) n * (1 + listHeight2 L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < absoluteLogProjectiveHeight x) :
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ absoluteLogProjectiveHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight2 L) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  obtain ⟨y, hy0, hy, hh⟩ := explicit_split_subspace_bound r R _ n hr K rfl L T infiniteRowIndex finiteRowIndex hF x hx
    (by
      rw [Real.rpow_def_of_pos (height_and_frame_norm_properties.2.2.1 K r x hx).1]
      refine hle.trans (le_of_eq (congrArg Real.exp ?_))
      rw [absoluteLogProjectiveHeight]
      field_simp)
    (by
      rw [subspaceHeightParameter, placesNormProduct, Real.log_prod fun v _ => Nat.cast_ne_zero.2
        (Ideal.absNorm_eq_zero_iff.not.2 v.maximalIdeal.ne_bot)]
      exact hlt)
  exact ⟨y, hy0, hy, by simpa using hh⟩

end ArithBounds.SubspaceTheorem2
