/- Reading edition
Defines a computable field bound for realizations of fourfold block diagonal periods,
controlling both the number field degree and logarithmic absolute discriminant.
-/

import P.Periods.E.EndomorphismRingsAndPeriodLattices

namespace PeriodLatticeRealization

open Matrix NumberField AbelianVarietyGalois

variable {κ : Type} [Fintype κ] {g : ℕ}

noncomputable def fourfoldPeriodMatrix (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin (g * 4)) ((Fin g ⊕ Fin g) × Fin 4) ℂ :=
  (blockDiagonal fun _ : Fin 4 => periodMatrix Ω).submatrix finProdFinEquiv.symm id

def IsPeriodNormalization (P : Matrix (Fin g) κ ℂ) (W : Matrix (Fin g) (Fin g) ℂ) : Prop := Transcendence.K.CellAssignment W ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ z, z ∈ periodLattice3 W ↔ ∃ m : κ → ℤ, N *ᵥ z = P *ᵥ fun i => (m i : ℂ)

def FourfoldPeriodFieldBound : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ n M, M ≠ 0 → 8 ∣ M → HoldsForBoundedPeriodLattices n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, IsSiegelLatticeEmbedding Λ Ω ∧ ∀ W, IsPeriodNormalization (fourfoldPeriodMatrix Ω) W →
    ∃ (L : ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint (8 * g * 4) M L), z.Ω = W ∧ Module.finrank ℚ L ≤ D (n + M) ∧
      Real.log |(discr L : ℝ)| ≤ D (n + M)

end PeriodLatticeRealization
