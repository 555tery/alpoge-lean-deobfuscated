/- Reading edition
Expands grid contractions over local sums, bounds their absolute values and tensor
valuations, and realizes tensor powers on finer grids via boundary reindexing.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts
public import P.Auxiliary.L.LogComplexityFunctionals
import P.Auxiliary.W.WordExpansionOfTensorPowers

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem gridContraction_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : ImportedHeightTransferSite g → ι → (CellSide → Q) → ℚ) :
    gridContraction2 (fun s => ∑ i, B s i) = ∑ i : ImportedHeightTransferSite g → ι, gridContraction2 fun s => B s (i s) :=
  MonicPolynomialData.gridContraction_sum B
theorem abs_gridContraction_le (B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) (x) : |(gridContraction2 B x :
    ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  MonicPolynomialData.abs_gridContraction_le B x
theorem val_gridContraction_le {P : Type} (F : TensorValuation P) (B : ImportedHeightTransferSite g → (CellSide →
    Q) → ℚ) (Φ : GridEdge g → P) :
    F.val (mkLabeled (gridContraction2 B) (Φ ∘ boundaryEdge)) ≤ ∑ s, F.val (mkLabeled (B s) (Φ ∘ cellEdge s)) :=
  MonicPolynomialData.val_gridContraction_le F B Φ

variable (L : Fin 3 → (CellSide → Q) → ℚ)

theorem tensor_sum_eq_sum_initial_zero_sets (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    fixedMultiplicityTensor L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * combined_hypotheses L k τ M z :=
  MonicPolynomialData.tensor_sum_eq_sum_initial_zero_sets L τ hμ z
theorem remaining_factor_congr (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : CellSide → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : combined_hypotheses L k τ M z = combined_hypotheses L k τ M z' :=
  MonicPolynomialData.remaining_factor_congr L τ M h

theorem exists_common_frame_coordinates {e b : ℝ} (h : Split2 L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (Compatibility g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * scale2 j (line_estimates g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ admissibleMultiplicityFamilies g k j A A', (bigTensor (X := fun _ _ => Fin k → Q) (fun i =>
            glue2 L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  MonicPolynomialData.exists_common_frame_coordinates h g k j A A' θ

theorem exists_tensorPow_grid_refinement [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : Compatibility (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : Compatibility a → Fin n → Q,
      scale2 n (line_estimates a Q) x = scale2 j (line_estimates (a * h) (Fin k → Q)) fun e => r e (x (coarsenBoundary e)) :=
  MonicPolynomialData.exists_tensorPow_grid_refinement hn

end TensorWordExpansion

end AuxiliaryTheory
