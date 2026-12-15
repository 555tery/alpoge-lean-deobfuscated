/- Reading edition
The proof combines decidability and zero set results for linear recurrences with a
computable explicit Skolem bound and an explicit onset of periodicity. It also supplies a
positivity decision procedure and explicit sign thresholds for simple recurrences.
-/

import Statements.SkolemProblem
import P.Roth.C.ComputableSkolemZeroSets
import P.Roth.P.PrimitiveRecursiveExplicitSkolemBound
import P.Roth.E.ExplicitSkolemPeriodicity
import P.Roth.C.ComputableSimpleRecurrencePositivity
import P.Roth.S.SevenfoldPositivityTower

set_option smartUnfolding false in
theorem SkolemProblemProof.definitions_eq :
    @SkolemProblem.AbcStatement.tower = @_root_.StatementData.expTower ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recStep = @_root_.ArithmeticCore.Roth2.Subspace2.reverseStateRecurrenceStep ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeq = @_root_.ArithmeticCore.Roth2.Subspace2.reverseStateRecurrenceTerm ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound = @_root_.ArithmeticCore.Roth2.Subspace2.FirstZeroWithinBound ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeqList = @_root_.ArithmeticCore.Roth2.Subspace2.paddedSkolemSequence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable = @_root_.ArithmeticCore.Roth2.Subspace2.SkolemZeroExistenceDecidable ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet = @_root_.ArithmeticCore.Roth2.Subspace2.ComputableSkolemZeroDescription ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.ArithmeticCore.Roth2.Subspace2.IsLinearRecurrence2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.ArithmeticCore.Roth2.Subspace2.recurrenceCharPoly2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence = @_root_.ArithmeticCore.Roth2.Subspace2.IsSimpleRecurrence2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.torsionBound = @_root_.ArithmeticCore.Roth2.Subspace2.torsionBound2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.ZerosPeriodicFrom = @_root_.ArithmeticCore.Roth2.Subspace2.ZerosPeriodicStrictlyAfter ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.ArithmeticCore.Roth2.Subspace2.skolemResiduePeriod ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic = @_root_.ArithmeticCore.Roth2.Subspace2.UniformZeroPeriodicity ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit = @_root_.ArithmeticCore.Roth2.Subspace2.explicitSkolemSearchBound ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith = @_root_.ArithmeticCore.Roth2.Subspace2.EventualNonnegativityCutoff ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith = @_root_.ArithmeticCore.Roth2.Subspace2.FiniteNonnegativityTest ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.ArithmeticCore.Roth2.Subspace2.forwardDotRecurrenceStep ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence = @_root_.ArithmeticCore.Roth2.Subspace2.forwardListRecurrenceTerm ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.ArithmeticCore.Roth2.Subspace2.SimpleRecurrenceListInput ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit = @_root_.ArithmeticCore.Roth2.Subspace2.sevenfoldSignBound :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SkolemProblemProof.target_matches :
    SkolemProblem.Statement = ((type_of% @ArithmeticCore.Roth2.Subspace2.skolem_zero_existence_decidable) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.skolem_zero_description_computable) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.first_zero_within_explicit_bound) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.explicit_skolem_bound_computable) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.simple_list_nonnegativity_decidable) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.zeros_periodic_after_explicit_bound) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.sevenfold_bound_for_both_sign_tests)) :=
  rfl

theorem SkolemProblemProof.published_result : SkolemProblem.Statement :=
  ⟨@ArithmeticCore.Roth2.Subspace2.skolem_zero_existence_decidable,
    @ArithmeticCore.Roth2.Subspace2.skolem_zero_description_computable,
    @ArithmeticCore.Roth2.Subspace2.first_zero_within_explicit_bound,
    @ArithmeticCore.Roth2.Subspace2.explicit_skolem_bound_computable,
    @ArithmeticCore.Roth2.Subspace2.simple_list_nonnegativity_decidable,
    @ArithmeticCore.Roth2.Subspace2.zeros_periodic_after_explicit_bound,
    @ArithmeticCore.Roth2.Subspace2.sevenfold_bound_for_both_sign_tests⟩
