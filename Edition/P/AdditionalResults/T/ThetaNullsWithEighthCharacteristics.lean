/- Reading edition
Defines theta null values with characteristics indexed modulo eight by summing complex
exponentials of shifted quadratic expressions over integer vectors.
-/

import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints

namespace LevelEightTheta

open Matrix Height
section
variable {g : ℕ} (Ω Ω' : Matrix (Fin g) (Fin g) ℂ)

noncomputable def null (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

end

end LevelEightTheta
