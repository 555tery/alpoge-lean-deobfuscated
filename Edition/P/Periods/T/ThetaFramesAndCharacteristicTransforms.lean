/- Reading edition
Defines quadratic theta jets, their frame determinants, characteristic phases, and
surjective reindexings that relate theta constants and fourth powers of frame determinants
by prescribed scalings.
-/

import P.AdditionalResults.M.MathlibPairedImportEntry
import P.Periods.S.SiegelReductionDefinitions
import P.Periods.T.ThetaJetCoordinateHeightParameters

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ}

def quadraticMonomial (t : Option (SymmetricIndex g)) (x : Fin g → ℝ) : ℂ := t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def quadraticThetaJet (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (t : Option (SymmetricIndex g)) : ℂ :=
  weightedThetaConstant Ω a (quadraticMonomial t)

noncomputable def quadraticThetaJetDeterminant (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (SymmetricIndex g) → V (Fin g)) : ℂ :=
  (of fun s t => quadraticThetaJet Ω (A s) t).det

noncomputable def thetaCharacteristicPhase (b : LayeredIndex (Fin g) M) : ℂ := ex (hcLe2 (point2 b).1 ⬝ᵥ hcLe2 (point2 b).2)

@[ext] structure CharacteristicPermutation (g M : ℕ) where
  map : LayeredIndex (Fin g) M → LayeredIndex (Fin g) M
  phase : LayeredIndex (Fin g) M → ℂ
  surjective : Function.Surjective map
  hPhasePow : ∀ b, phase b ^ (4 * M ^ 2) = 1
  rowSupportSize : ∀ χ, IsCharacteristicCover2 χ → IsCharacteristicCover2 (map ∘ χ)

namespace CharacteristicPermutation

variable (s : CharacteristicPermutation g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : LayeredIndex (Fin g) M) : ℂ :=
  s.phase b * thetaConstant M Ω (s.map b)

noncomputable def tripleForm (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * thetaFrameDeterminant M Ω (s.map ∘ f)) ^ 4

def AffineCompatible (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ thetaConstant M Ω = c • s.null W ∧
  (fun f => thetaFrameDeterminant M Ω f ^ 4) = c ^ (4 * thetaFrameExponent g) • s.tripleForm W

def IsBiTotal : Prop := (∀ Ω, CellAssignment Ω → ∃ W, CellAssignment W ∧ s.AffineCompatible Ω W) ∧ ∀ W, CellAssignment W → ∃ Ω, CellAssignment Ω ∧ s.AffineCompatible Ω W

end CharacteristicPermutation

end PeriodLatticeRealization
