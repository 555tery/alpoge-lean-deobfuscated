/- Reading edition
The argument converts the pairs underlying the divisorial height inequality while
preserving their field, coordinates, derivations and boundary equations. It combines the
imported quantitative Lang–Vojta inequality with the implication from logarithmic forms to
divisorial forms.
-/

import Statements.BombieriLangHeights
import P.Arithmetic.A.AssembledExplicitInequalitiesPart2

namespace BombieriLangHeightsProof

theorem definitions_eq :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.ArithmeticCore.V.Vojta.Bounded2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.ArithmeticCore.V.Vojta.Exceptional2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.ArithmeticCore.V.Vojta.AlgOfSize2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.ArithmeticCore.V.Vojta.QuotOfSize2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.ArithmeticCore.V.Vojta.Specialises2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.ArithmeticCore.V.SchemeSetting2.IsDivisorial2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def toPair (P : BombieriLangHeights.AbcStatement.Pair) : _root_.StatementData.Pair :=
  @_root_.StatementData.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.adjoin_x P.n P.der P.r P.g P.deg P.homogeneous P.proper

def ofPair (P : _root_.StatementData.Pair) : BombieriLangHeights.AbcStatement.Pair :=
  @BombieriLangHeights.AbcStatement.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.auxProof P.n P.shiftDerivation P.r P.g P.deg P.homogeneous P.proper

theorem inverse : (∀ P, ofPair (toPair P) = P) ∧ ∀ P, toPair (ofPair P) = P :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem lang_vojta_with_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.DivisorialModels.LangVojtaWith G ↔ _root_.ArithmeticCore.ProofSteps.ImportedLangVojtaWith G :=
  ⟨fun h g P => h g (ofPair P), fun h g P => h g (toPair P)⟩

theorem logFormsAreDivisorialIffImported : BombieriLangHeights.LogFormsAreDivisorial ↔ (type_of% @ArithmeticCore.ProofSteps.importedLogFormsAreDivisorialProof) :=
  ⟨fun h {P m k f} => h (ofPair P) m k f, fun h P m k f => @h (toPair P) m k f⟩

theorem iff : BombieriLangHeights.WithForms ↔ ((type_of% @ArithmeticCore.ProofSteps.importedQuantitativeLangVojtaProof) ∧
    (type_of% @ArithmeticCore.ProofSteps.importedLogFormsAreDivisorialProof)) :=
  and_congr (lang_vojta_with_iff _) logFormsAreDivisorialIffImported

theorem published_result : BombieriLangHeights.WithForms :=
  iff.2 ⟨ArithmeticCore.ProofSteps.importedQuantitativeLangVojtaProof, @ArithmeticCore.ProofSteps.importedLogFormsAreDivisorialProof⟩

end BombieriLangHeightsProof
