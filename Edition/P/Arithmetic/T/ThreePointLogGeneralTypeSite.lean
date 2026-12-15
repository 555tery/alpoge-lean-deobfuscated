/- Reading edition
Defines the existence of a one-dimensional log general type site for the cubic X0X1(X1 −
X0) specialising to every pair (1, t), and an implication from matrix selection.
-/

import P.Arithmetic.L.LogGeneralTypeHeightStatements
import P.Arithmetic.A.ArithmeticSearchStatementInterfaces

noncomputable section

namespace ArithmeticCore.DoubleExpInput

open MvPolynomial V.SchemeSetting2 V.Vojta HeightTransfer2

def EquivariantFiltrationPair : Prop := ∃ (g : ℕ) (Y : ImportedHeightTransferSite 1), Y.n = 1 ∧ Data2 (M := 1) g ![X 0 * X 1 * (X 1 - X 0)] (fun _ => 3) ![] ∧
  Y.Size2 g ∧ aeval Y.x (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
  LogGeneral2 Y ![X 0 * X 1 * (X 1 - X 0)] 3 ∧ ∀ (F : Type) [Field F] (t : F), Specialises2 Y.x ![1, t]

def ThreePointSiteFromMatrixSelection : Prop := SearchHeights2.DualBasisAndAlgebraicRelations → EquivariantFiltrationPair

end ArithmeticCore.DoubleExpInput
