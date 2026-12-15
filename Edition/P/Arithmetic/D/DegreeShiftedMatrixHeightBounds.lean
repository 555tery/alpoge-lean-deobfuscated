/- Reading edition
Constructs a system from matrix data and applies uniform coordinate estimates to derive
bounds with growth evaluated at n + d.
-/

module
public import P.Arithmetic.S.ShiftedMatrixHeightReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
open HeightFunctions NumberField Height MvPolynomial Module ArithmeticCore.V.CenteredGaussianCombinations ArithmeticCore.V.Vojta

namespace DegreeShiftedMatrixBounds

private theorem one_le_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 1 ≤ G b :=
  (Nat.one_le_pow _ _ (by omega)).trans (hG.2 b)

end DegreeShiftedMatrixBounds

open DegreeShiftedMatrixBounds in
theorem matrix_bounds_of_uniform_coordinates : ShiftedMatrixHeightReduction := by
  intro hSetup8 G d hG hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ hd x v h0 hDetAux4 hWitness hvRho
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : ArithmeticCore.V.MatrixHeightBoundExists.UniformCoordinateBounds S d (1 / (n + 1)) (G (n + d)) (G (n + d)) :=
    hSetup8 S d _ _ _ (by positivity) (one_le_growth3 hG _) (Nat.cast_nonneg _)
      fun lead hlead => hN S lead n d hlead hn hρ
  exact hB F hd x v ⟨h0, hDetAux4, hWitness, hvRho⟩

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
