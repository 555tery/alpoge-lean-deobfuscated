/- Reading edition
Defines a symplectic correspondence between period matrices and formulates computable
statements asserting normalization of lattices into Siegel form and transfer of theta
height bounds along such correspondences.
-/

import P.Periods.E.EffectivePeriodLatticeFiniteness

namespace PeriodLatticeRealization

open Matrix

variable {g h : ℕ}

def HasPolarizedPeriodMaps (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * periodMatrix Ω = periodMatrix W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

def ComputableLatticeNormalization : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j, 2 * h ≤ t → IsSiegelLatticeEmbedding Λ W → IsComplexStructure (periodMatrix W) j →
  GeneratedBySmallTrace j (-J (Fin h) ℤ) t → ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, Transcendence.K.CellAssignment Ω ∧ N.det ≠ 0 ∧
    (∀ z, N *ᵥ z ∈ Λ → z ∈ periodLattice3 Ω) ∧ (∀ z ∈ periodLattice3 Ω, (H t).factorial • N *ᵥ z ∈ Λ) ∧
      HasPolarizedPeriodMaps Ω W (H t).factorial

def IsogenyHeightTransfer : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k n : ℕ) (L : AbelianVarietyGalois.ComplexSubfield) [NumberField L]
  (z : AlgebraicThetaPoint g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → Module.finrank ℚ L ≤ n → Transcendence.K.CellAssignment W →
  HasBoundedThetaHeight n W → HasPolarizedPeriodMaps z.Ω W k → HasBoundedThetaHeight (H n) z.Ω

end PeriodLatticeRealization
