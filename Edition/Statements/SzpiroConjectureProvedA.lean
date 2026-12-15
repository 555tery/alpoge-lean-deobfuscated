/- Reading edition
The argument identifies the explicit sharp constant by unfolding its formula and matching
the exponential towers. Rewriting the field inequality and its constant then transfers
both the number field bound and the computability of the constant from the imported
results.
-/

import Statements.SzpiroConjecture
import P.Arithmetic.I.ImportedConstantSpecifications
import P.Arithmetic.C.ConstantComputability

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SzpiroNumberFieldProof.tower_eq : @SzpiroConjecture.AbcStatement.tower = @_root_.StatementData.expTower := rfl

theorem SzpiroNumberFieldProof.definitions_eq :
    @SzpiroConjecture.Corollaries.DivAt = @_root_.ArithmeticResults.DivAt2 ∧
    @SzpiroConjecture.Corollaries.IntegralAt = @_root_.ArithmeticResults.IntegralAt2 ∧
    @SzpiroConjecture.Corollaries.IsModelAt = @_root_.ArithmeticResults.IsModelAt2 ∧
    @SzpiroConjecture.Corollaries.minDiscOrd = @_root_.ArithmeticResults.minDiscOrd2 ∧
    @SzpiroConjecture.Corollaries.condExp = @_root_.ArithmeticResults.condExp2 ∧
    @SzpiroConjecture.Corollaries.logMinDisc = @_root_.ArithmeticResults.logMinDisc2 ∧
    @SzpiroConjecture.Corollaries.logTameCond = @_root_.ArithmeticResults.logTameCond2 ∧
    @SzpiroConjecture.Corollaries.szpiroIndex = @_root_.ArithmeticResults.szpiroIndex2 ∧
    @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.ArithmeticResults.szpiroFieldSharpConst2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroNumberFieldProof.sharpConstant_eq : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant = @_root_.ArithmeticCore.ExplicitConstantsForm2.importedSharpConstant := by
  funext d n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant _root_.ArithmeticCore.ExplicitConstantsForm2.importedSharpConstant
  rw [SzpiroNumberFieldProof.tower_eq]

theorem SzpiroNumberFieldProof.sharp_szpiro_field_predicate_eq : @SzpiroConjecture.Corollaries.SzpiroFieldSharpWith = @_root_.ArithmeticResults.ImportedSzpiroFieldSharpWith := rfl

theorem SzpiroNumberFieldProof.szpiro_field_sharp_constant_eq : @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.ArithmeticResults.szpiroFieldSharpConst2 := rfl

theorem SzpiroNumberFieldProof.target_matches :
    SzpiroConjecture.OverField = (type_of% (@ArithmeticCore.Effective.ImportedConstantSpecs.importedFieldBounds).1) ∧
    SzpiroConjecture.ConstantComputable = (type_of% @ArithmeticCore.Effective.PrimrecClosure.importedConstantComputable) := by
  unfold SzpiroConjecture.OverField SzpiroConjecture.ConstantComputable
  rw [SzpiroNumberFieldProof.sharpConstant_eq, SzpiroNumberFieldProof.sharp_szpiro_field_predicate_eq, SzpiroNumberFieldProof.szpiro_field_sharp_constant_eq]
  exact ⟨rfl, rfl⟩

theorem SzpiroNumberFieldProof.published_result : SzpiroConjecture.OverField ∧ SzpiroConjecture.ConstantComputable :=
  ⟨SzpiroNumberFieldProof.target_matches.1.mpr (@ArithmeticCore.Effective.ImportedConstantSpecs.importedFieldBounds).1,
    SzpiroNumberFieldProof.target_matches.2.mpr @ArithmeticCore.Effective.PrimrecClosure.importedConstantComputable⟩
