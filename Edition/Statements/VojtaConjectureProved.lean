/- Reading edition
The proof pairs the explicit Vojta inequality with the result covering both bounded and
unrestricted extension degrees. The reverse direction of an imported equivalence converts
this conjunction into the public statement.
-/

import Statements.VojtaConjectureDefinitions
import P.Arithmetic.E.EffectiveHeightInequalityAssembly

theorem VojtaConjectureProof.published_result : VojtaConjecture.Statement :=
  VojtaStatementTransport.iff.mpr ⟨ArithmeticCore.VarietyHeights.importedVojtaExplicitProof, ArithmeticCore.VarietyHeights.importedVojtaBothDegreesProof⟩
