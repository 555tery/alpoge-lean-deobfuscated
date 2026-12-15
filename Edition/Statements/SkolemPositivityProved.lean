/- Reading edition
The proof assembles ten results on recurrence class forms, effective sign thresholds, and
decision procedures for positivity and ultimate positivity. It also shows how the
positivity algorithm for classes of dominant degree zero applies to simple recurrences.
-/

import Statements.SkolemPositivity
import P.Roth.S.SimpleRecurrenceNonnegativityDeciders
import P.Roth.C.ComputableSimpleRecurrencePositivity

theorem SkolemPositivityProof.definitions_eq :
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.ArithmeticCore.Roth2.Subspace2.IsLinearRecurrence2 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.ArithmeticCore.Roth2.Subspace2.recurrenceCharPoly2 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.torsionBound = @_root_.ArithmeticCore.Roth2.Subspace2.torsionBound2 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum = @_root_.ArithmeticCore.Roth2.Subspace2.exponentialPolynomialValue ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.ArithmeticCore.Roth2.Subspace2.skolemResiduePeriod ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.ArithmeticCore.Roth2.Subspace2.forwardDotRecurrenceStep ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence = @_root_.ArithmeticCore.Roth2.Subspace2.forwardListRecurrenceTerm ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.ArithmeticCore.Roth2.Subspace2.SimpleRecurrenceListInput ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence = @_root_.ArithmeticCore.Roth2.Positivity2.BoundedRecurrenceData ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsClassForm = @_root_.ArithmeticCore.Roth2.Positivity2.ResidueClassExponentialForm ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecList = @_root_.ArithmeticCore.Roth2.Positivity2.ValidRecurrenceListInput ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantModulus = @_root_.ArithmeticCore.Roth2.Positivity2.dominantModulus2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices = @_root_.ArithmeticCore.Roth2.Positivity2.maximalModulusIndices ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantPart = @_root_.ArithmeticCore.Roth2.Positivity2.realDominantPart ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantDegree = @_root_.ArithmeticCore.Roth2.Positivity2.maximalDominantDegree ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantLead = @_root_.ArithmeticCore.Roth2.Positivity2.dominantLead2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantCount = @_root_.ArithmeticCore.Roth2.Positivity2.dominantMultiplicitySum ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass = @_root_.ArithmeticCore.Roth2.Positivity2.IsStableClass2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass = @_root_.ArithmeticCore.Roth2.Positivity2.IsOscillatingClass2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsCriticalClass = @_root_.ArithmeticCore.Roth2.Positivity2.IsCriticalClass2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsTameClass = @_root_.ArithmeticCore.Roth2.Positivity2.IsTameClass2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassesSatisfy = @_root_.ArithmeticCore.Roth2.Positivity2.AllNonemptyClassesSatisfy ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists = @_root_.ArithmeticCore.Roth2.Positivity2.ClassFormExists2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount = @_root_.ArithmeticCore.Roth2.Positivity2.ClassMultiplicityBound ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith = @_root_.ArithmeticCore.Roth2.Positivity2.StrictDominantSignAgreement ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdEffective = @_root_.ArithmeticCore.Roth2.Positivity2.ComputableSignAgreementThreshold ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith = @_root_.ArithmeticCore.Roth2.Positivity2.ClassDichotomyWith2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyEffective = @_root_.ArithmeticCore.Roth2.Positivity2.ClassDichotomyEffective2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityDecisionOn = @_root_.ArithmeticCore.Roth2.Positivity2.PositivityDecisionOn2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.UltimatePositivityDecisionOn = @_root_.ArithmeticCore.Roth2.Positivity2.UltimatePositivityDecisionOn2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating = @_root_.ArithmeticCore.Roth2.Positivity2.PositivityStableOrOscillating2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant = @_root_.ArithmeticCore.Roth2.Positivity2.DominantDegreeZeroDecisions ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame = @_root_.ArithmeticCore.Roth2.Positivity2.PositivityTame2 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive = @_root_.ArithmeticCore.Roth2.Positivity2.NonnegativityUpToOrderFive :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SkolemPositivityProof.target_matches :
    SkolemPositivity.Statement = ((type_of% @ArithmeticCore.Roth2.Positivity2.classFormExistenceProof) ∧
      (type_of% @ArithmeticCore.Roth2.Positivity2.classFormCountProof) ∧
      (type_of% @ArithmeticCore.Roth2.Positivity2.effectiveSignThresholdProof) ∧
      (type_of% @ArithmeticCore.Roth2.Positivity2.stableOrOscillatingPositivityProof) ∧
      (type_of% @ArithmeticCore.Roth2.Positivity2.tamePositivityProof) ∧
      (type_of% @ArithmeticCore.Roth2.Positivity2.simpleDominantPositivityProof) ∧
      (type_of% @ArithmeticCore.Roth2.Positivity2.nonnegativity_up_to_order_five) ∧
      (type_of% @ArithmeticCore.Roth2.Positivity2.simpleListDominantProof) ∧
      (type_of% @ArithmeticCore.Roth2.Positivity2.simple_nonnegativity_via_class_forms) ∧
      (type_of% @ArithmeticCore.Roth2.Positivity2.simple_eventual_nonnegativity_decidable)) :=
  rfl

theorem SkolemPositivityProof.published_result : SkolemPositivity.Statement :=
  ⟨@ArithmeticCore.Roth2.Positivity2.classFormExistenceProof,
    @ArithmeticCore.Roth2.Positivity2.classFormCountProof,
    @ArithmeticCore.Roth2.Positivity2.effectiveSignThresholdProof,
    @ArithmeticCore.Roth2.Positivity2.stableOrOscillatingPositivityProof,
    @ArithmeticCore.Roth2.Positivity2.tamePositivityProof,
    @ArithmeticCore.Roth2.Positivity2.simpleDominantPositivityProof,
    @ArithmeticCore.Roth2.Positivity2.nonnegativity_up_to_order_five,
    @ArithmeticCore.Roth2.Positivity2.simpleListDominantProof,
    @ArithmeticCore.Roth2.Positivity2.simple_nonnegativity_via_class_forms,
    @ArithmeticCore.Roth2.Positivity2.simple_eventual_nonnegativity_decidable⟩

theorem SkolemPositivityProof.row :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple =
      (type_of% @ArithmeticCore.Roth2.Subspace2.simple_list_nonnegativity_decidable) :=
  rfl

theorem SkolemPositivityProof.implies (h : SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant)
    (b : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant) :
    type_of% @ArithmeticCore.Roth2.Subspace2.simple_list_nonnegativity_decidable :=
  SkolemPositivityProof.row.mp (Exists.elim h.1 fun f hf =>
    ⟨f, hf.1, fun a init hs => hf.2 a init (b a init hs).1 (b a init hs).2⟩)
