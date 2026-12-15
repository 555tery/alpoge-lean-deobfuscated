/- Reading edition
Encodes symmetric matrices with halved diagonal entries, verifies the induced action on
reduced coordinates, and defines partial inversion of the first coordinate.
-/

module
public import P.AbelianHeights.S.SiegelChartThetaJacobians

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def symmetricMatrixCoords (τ : Matrix (Fin g) (Fin g) ℂ) : SymmetricIndex g → ℂ :=
  fun p => if p.1.1 = p.1.2 then τ p.1.1 p.1.1 / 2 else τ p.1.1 p.1.2

theorem matrix_of_symmetric_coords {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    symmetricMatrixOfCoords (symmetricMatrixCoords τ) = τ := by
  ext i j
  rw [symmetricMatrixOfCoords_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [symmetricMatrixCoords, h.le, not_le.2 h, h.ne]
  · simp only [symmetricMatrixCoords, le_refl, dite_true, ite_true]
    ring
  · simp [symmetricMatrixCoords, h.le, not_le.2 h, h.ne, hτ.apply i j]

def reducedChartAction (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (x : ExtendedSymmetricIndex g → ℂ) : ExtendedSymmetricIndex g → ℂ :=
  fun o => o.elim (x none * factor (symmetricMatrixOfCoordinates x)) fun p => symmetricMatrixCoords (act (symmetricMatrixOfCoordinates x)) p

theorem evaluation_matrix_reduced_action {act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hact : ∀ τ, τ.IsSymm → (act τ).IsSymm) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : ExtendedSymmetricIndex g → ℂ) :
    symmetricMatrixOfCoordinates (reducedChartAction act factor x) = act (symmetricMatrixOfCoordinates x) := by
  exact matrix_of_symmetric_coords (hact _ (symmetricMatrixOfCoords_isSymm _))

theorem reduced_chart_action_none (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
    (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : ExtendedSymmetricIndex g → ℂ) :
    reducedChartAction act factor x none = x none * factor (symmetricMatrixOfCoordinates x) := rfl

def partialInversionMatrix (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def partialInversionVector (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) : Fin (g + 1) → ℂ :=
  fun i => if i = 0 then z 0 / τ 0 0 else z i - z 0 * τ 0 i / τ 0 0

def partialInversionFactor (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : ℂ := (-I * τ 0 0) ^ (-(1 / 2 : ℂ))

end ArithmeticCore.AbelianHeights2
