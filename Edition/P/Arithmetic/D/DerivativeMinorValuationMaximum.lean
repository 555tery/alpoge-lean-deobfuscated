/- Reading edition
Establishes identities for two-coordinate derivative minors, defines their maximum
valuation, and expresses the normalized maximum as a quotient by the squared coordinate
maximum.
-/

import P.Arithmetic.R.ResidualEighthRootCloseness

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)

theorem derivative_minor_three_term_identity (c : Fin 4 → F) (k l m : Fin 4) :
    c m * derivativeBracket D c k l = c k * derivativeBracket D c m l + c l * derivativeBracket D c k m := by
  simp only [derivativeBracket]; ring

theorem valuation_derivative_minor_swap (c : Fin 4 → F) (k l : Fin 4) : v (derivativeBracket D c k l) =
    v (derivativeBracket D c l k) := by
  have : derivativeBracket D c k l = -derivativeBracket D c l k := by simp only [derivativeBracket]; ring
  rw [this, Valuation.map_neg]

theorem weighted_minor_identity_of_octic [CharZero F] (c : Fin 4 → F) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * derivativeBracket D c 2 3 = c 0 ^ 7 * derivativeBracket D c 0 3 - c 1 ^ 7 * derivativeBracket D c 1 3 := by
  have hD : D (c 0 ^ 8 + c 3 ^ 8) = D (c 1 ^ 8 + c 2 ^ 8) := by rw [e]
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have hAuxBound : (8 : F) ≠ 0 := by exact_mod_cast (by norm_num : (8 : ℕ) ≠ 0)
  have h' : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    apply mul_left_cancel₀ hAuxBound
    linear_combination hD
  simp only [derivativeBracket]
  linear_combination -(D (c 3)) * e + c 3 * h'

def maxMinorValuation (c : Fin 4 → F) : Γ := Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2)

theorem minor_valuation_le_max (c : Fin 4 → F) (k l : Fin 4) : v (derivativeBracket D c k l) ≤ maxMinorValuation D v c :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (k, l))

theorem exists_minor_valuation_eq_max (c : Fin 4 → F) : ∃ k l, v (derivativeBracket D c k l) = maxMinorValuation D v c := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2))
  exact ⟨q.1, q.2, hq.symm⟩

theorem normalized_max_eq_max_div_coord_sq (c : Fin 4 → F) : f670928 D v c = maxMinorValuation D v c / n746359 v c ^ 2 := rfl

end
end ArithmeticCore.GaussNorm
