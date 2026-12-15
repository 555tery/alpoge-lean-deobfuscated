/- Reading edition
Identifies scalar and nonzero vector heights over a number field with the corresponding
logarithmic heights divided by the field degree.
-/

module
public import P.Roth.N.NormalizedHeightAndRadicalReductions

public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private theorem affine_height_eq_log_height_div_finrank2 {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (hx : x ≠ 0) :
    affineHeight2 x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight2, relativeLogHeight2, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem scalar_height_eq_log_height_div_degree {K : Type} [Field K] [NumberField K] (a : K) :
    scalarHeight a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have h1 : (Fin.cons 1 ![a] : Fin 2 → K) = ![1, a] := rfl
  have hNonzero : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  rw [scalarHeight, formHeight2, h1, affine_height_eq_log_height_div_finrank2 _ hNonzero, Height.logHeight₁_eq_logHeight,
    Height.logHeight_swap]

theorem normalized_log_height_identities : NormalizedHeightIdentities :=
  ⟨fun _ _ _ a => scalar_height_eq_log_height_div_degree a, fun _ _ _ _ x hx => affine_height_eq_log_height_div_finrank2 x hx⟩

end ArithmeticCore.Roth2.Subspace2
