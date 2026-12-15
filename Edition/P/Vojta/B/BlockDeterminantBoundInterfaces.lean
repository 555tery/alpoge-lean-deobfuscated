/- Reading edition
States interfaces for maximal-minor factorizations, a Schur-type block determinant
formula, stability of sloped bounds under bounded combinations, and their combination into
a product bound for block determinants.
-/

module
public import P.Vojta.A.AdelicLogTangentHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.MatrixMinors.RelativeTangentHeightAdditivityBound
open Matrix ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AtlasAssembly
open Fintype (card)

def MaximalMinorFactorization : Prop := ∀ (F ι β : Type) [Field F] [Fintype ι] [Fintype β] [DecidableEq ι]
  [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F), A.rank = card β →
    ∃ (e : β ↪ ι) (Λ : Matrix ι β F), (A.submatrix e id).det ≠ 0 ∧ A = Λ * A.submatrix e id ∧
      ∀ i j, w (Λ i j) ≤ 1

def SchurBlockDeterminantFormula : Prop := ∀ (F μ β : Type) [Field F] [Fintype μ] [Fintype β] [DecidableEq μ]
  [DecidableEq β], (∀ (A : Matrix (μ ⊕ β) μ F) (B : Matrix (μ ⊕ β) β F), B.rank < card β →
    (fromCols A B).det = 0) ∧
  ∀ (A : Matrix (μ ⊕ β) μ F) (B Λ : Matrix (μ ⊕ β) β F) (e : β ↪ μ ⊕ β)
    (σ : μ ≃ {i // i ∉ Set.range e}), B = Λ * B.submatrix e id →
    ∃ s : F, s ^ 2 = 1 ∧ (fromCols A B).det =
      s * (B.submatrix e id).det * ((A - Λ * A.submatrix e id).submatrix (fun k ↦ (σ k).1) id).det

def BoundedCombinationKeepsSlope : Prop := ∀ (ι β : Type) [Fintype β] (w : Option Nat.Primes) (x u : ι → ℚ)
  (v : β → ι → ℚ) (c : β → ℚ), WittCoeffFiltrationBound2 w 1 x u → (∀ j, WittCoeffFiltrationBound2 w 1 x (v j)) →
    (∀ j, placeNorm w (c j) ≤ 1) →
      WittCoeffFiltrationBound2 w 1 x (w.elim ((card β + 1 : ℚ)⁻¹) (fun _ ↦ 1) • (u - ∑ j, c j • v j))

def DifferentialFormIntegrality : Prop := ∀ (ι κ μ β : Type) [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ]
  [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ)
  (w : Option Nat.Primes) (b₁ b₂ : ℝ),
  (∀ (C' : Matrix β (κ ⊕ μ) ℚ) (C : Matrix β β ℚ),
    (∀ a, WittCoeffFiltrationBound2 w 1 x ((C' * fromRows V W + C * U) a)) → placeNorm w C.det ≤ b₁) →
  (∀ (C' : Matrix μ κ ℚ) (C : Matrix μ μ ℚ),
    (∀ a, WittCoeffFiltrationBound2 w 1 x ((C' * V + C * W) a)) → placeNorm w C.det ≤ b₂) →
  ∀ (C' : Matrix (μ ⊕ β) κ ℚ) (C : Matrix (μ ⊕ β) (μ ⊕ β) ℚ),
    (∀ a, WittCoeffFiltrationBound2 w 1 x ((C' * V + C * fromRows W U) a)) →
      placeNorm w C.det ≤ w.elim ((card β + 1 : ℝ) ^ card μ) (fun _ ↦ 1) * b₁ * b₂

def BlockDeterminantBoundFromParts : Prop := stages2.ProductFormulaProperties → MaximalMinorFactorization → SchurBlockDeterminantFormula → BoundedCombinationKeepsSlope → DifferentialFormIntegrality

end ArithmeticCore.V.AtlasAssembly.MatrixMinors.RelativeTangentHeightAdditivityBound
