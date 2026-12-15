/- Reading edition
Defines propositional statements about which coordinates attain the radius through
admissible correction values, and packages them as hypotheses for deriving coordinate
bounds from a cross pair.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes

def IsActiveIndex {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (u : Fin 4 → F) (k : Fin 4) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E ∧ nu2 w (u ∘ σ) E = pairingGrowth D w δ u

def LowPairAttainment : Prop := Loc → Val fun D u w δ q => w (u 0) < n746359 w u → w (u 1) < n746359 w u → IsActiveIndex D w δ q u 0 →
  (pp D w u 0 1 * pp D w u 1 3) ^ 7 = pairingGrowth D w δ u
def AttainmentTransfer : Prop := Loc → Val fun D u w δ q => o153732 D w u < f670928 D w u → w (u 0) = n746359 w u →
    IsActiveIndex D w δ q u 0 →
  IsActiveIndex D w δ q u 1
def AdmissiblePairExclusion : Prop := Loc → Val fun D u w δ q => ¬ HasSubmaximalPairing D w u →
    IsActiveIndex D w δ q u 0 → IsActiveIndex D w δ q u 1 →
  ¬ IsActiveIndex D w δ q u 2 → ¬ IsActiveIndex D w δ q u 3 → w (u 0) = n746359 w u ∧ w (u 1) = n746359 w u ∧
    (w (u 2) = n746359 w u → w (u 3) = n746359 w u → w (logDeriv2 D (u 0 / u 1)) < w (logDeriv2 D (u 0 / u 3)))
def CrossPairBounds : Prop := ForallNondegenerateSolutions fun D u => ∀ w, o153732 D w u < f670928 D w u → w (u 0 + u 1) < n746359 w u ∧
  ((∀ i, w (u i) = n746359 w u) → w (logDeriv2 D (u 0 / u 1)) < w (logDeriv2 D (u 0 / u 3)))
def AuxiliaryBoundsReduction : Prop := LowPairAttainment → AttainmentTransfer → AdmissiblePairExclusion →
    CrossPairBounds → PairIndexGapExclusionReduction

end ArithmeticCore.DiophantineExamples
