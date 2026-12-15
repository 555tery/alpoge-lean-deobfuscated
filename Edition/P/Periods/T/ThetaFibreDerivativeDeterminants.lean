/- Reading edition
Defines combined theta values and normalized derivatives in vector and symmetric matrix
directions, then forms determinants using the vector derivatives and theta values.
-/

import P.AbelianHeights.S.SiegelThetaConstantsAndFrameDeterminants

namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2 MvPolynomial

variable {g : ℕ}

abbrev ThetaEvaluationPoint (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev ThetaRowIndex (g M : ℕ) : Type := ThetaCharacteristic g M ⊕ ThetaCharacteristic g M

abbrev ThetaColumnIndex (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ SymmetricIndex g

noncomputable def combinedThetaValue (M : ℕ) (P : ThetaEvaluationPoint g) : ThetaRowIndex g M → ℂ :=
  Sum.elim (thetaConstant M P.1) (thetaSeries M P.1 P.2)

noncomputable def thetaJetEntry (M : ℕ) (P : ThetaEvaluationPoint g) (r : ThetaRowIndex g M) : ThetaColumnIndex g → ℂ
  | .inl (.inl e) => if e = r.isRight then combinedThetaValue M P r else 0
  | .inl (.inr j) =>
    deriv (fun t : ℂ => combinedThetaValue M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p =>
    deriv (fun t : ℂ => combinedThetaValue M (P.1 + t • symmetricDirection p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def thetaFibreDeterminant (M : ℕ) (f : Option (Fin g) →
    ThetaCharacteristic g M) (P : ThetaEvaluationPoint g) : ℂ :=
  (of fun s t : Option (Fin g) => thetaJetEntry M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

end Reduction24
