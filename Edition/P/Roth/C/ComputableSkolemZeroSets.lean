/- Reading edition
Combines recurrence and discriminant estimates to make the first-zero bound computable.
Periodicity of the zero predicate also gives a computable list of exceptional indices and
arithmetic progressions.
-/

import P.Roth.S.SubspaceArithmeticCorollaries
import P.Roth.S.SkolemReductionAssembly

namespace ArithmeticCore.Roth2.Subspace2

noncomputable def specializedSkolemBound (N M : ℕ) : ℕ :=
  zeroSearchCutoff (exponentialZeroBoundConstant (kappa40_2 specializedKappa39) heightGapDenominator) cubicDegreeBound N M

private theorem specialized_rec_bound_computable :
    Computable fun q : ℕ × ℕ × ℕ => exponentialZeroBoundConstant (kappa40_2 specializedKappa39) heightGapDenominator q.1 q.2.1 q.2.2 :=
  (rec_bound_computable2 _ heightGapDenominator (computable_derived_ternary_bound _ zeroSumConstant_computable)
    dimBound_computable).of_eq fun _ => rfl

private theorem cube_bound_computable : Computable fun q : ℕ × ℕ => cubicDegreeBound q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [cubicDegreeBound]; ring

theorem skolem_zeros_periodic :
    UniformZeroPeriodicity skolemResiduePeriod
      (zeroPeriodicityCutoff (exponentialZeroBoundConstant (kappa40_2 specializedKappa39) heightGapDenominator) cubicDegreeBound) :=
  skolem_periodicity_of_bounds _ _ specialized_rec_bound_valid cube_bound_valid

theorem specialized_skolem_bound_valid : FirstZeroWithinBound specializedSkolemBound :=
  skolem_bound_of_bounds _ _ specialized_rec_bound_valid cube_bound_valid

theorem specialized_skolem_bound_computable : Computable₂ specializedSkolemBound :=
  (computable_skolem_period_and_bounds _ _ specialized_rec_bound_computable cube_bound_computable).2.2

theorem skolem_bound_exists : ComputableRecurrenceZeroBound :=
  ⟨specializedSkolemBound, specialized_skolem_bound_computable, specialized_skolem_bound_valid⟩

theorem skolem_zero_existence_decidable : SkolemZeroExistenceDecidable :=
  skolem_decidable_of_computable_bound computable_recSeqList _ specialized_skolem_bound_computable specialized_skolem_bound_valid

theorem skolem_zero_description_computable : ComputableSkolemZeroDescription := by
  have hc := computable_skolem_period_and_bounds _ _ specialized_rec_bound_computable cube_bound_computable
  exact computable_zeros_of_periodicity computable_recSeqList _ _ hc.1 hc.2.1 skolem_zeros_periodic

end ArithmeticCore.Roth2.Subspace2
