/- Reading edition
Defines local preimage indices and formulates reductions from unimodular block
decomposition, integral approximation and maximal minors to determinant formulas and
single-place index bounds.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open ArithmeticCore.Roth2.Subspace2 (mixedEmbeddingCoords)
open scoped Classical

section Defs
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (n) in
def localIntegralVectors (w : FinitePlace F) : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, w (a k) ≤ 1}
  add_mem' ha hb k := (FinitePlace.add_le w _ _).trans (max_le (ha k) (hb k))
  zero_mem' k := by simp
  neg_mem' ha k := by simpa using ha k

def localIntegralPreimage (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : AddSubgroup (Fin n → F) :=
  (localIntegralVectors n w).comap (Matrix.mulVecLin B).toAddMonoidHom

def localPreimageIndex (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : ℕ :=
  ((localIntegralVectors n w).addSubgroupOf (localIntegralPreimage w B)).index

def IsLocallyUnimodular (w : FinitePlace F) (U : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i k, w (U i k) ≤ 1) ∧ w U.det = 1

def scalarBlockDiagonal (d : F) (B : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons d 0 : Fin (n + 1) → F)
    (fun i => (Fin.cons 0 (B i) : Fin (n + 1) → F)))
end Defs

def SinglePlaceIntegralApproximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (x : F), ∃ a : F, w (x - a) ≤ 1 ∧ ∀ v : FinitePlace F, v ≠ w → v a ≤ 1

def ScalarLocalIndexFormula : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (d : F), d ≠ 0 → w d ≤ 1 → (localPreimageIndex w !![d] : ℝ) = (w d)⁻¹

def LocalIndexUnimodularInvariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (U B : Matrix (Fin n) (Fin n) F), IsLocallyUnimodular w U →
  localPreimageIndex w (U * B) = localPreimageIndex w B ∧ localPreimageIndex w (B * U) = localPreimageIndex w B

def LocalIndexBlockProduct : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (d : F) (B : Matrix (Fin n) (Fin n) F),
  localPreimageIndex w (scalarBlockDiagonal d B) = localPreimageIndex w !![d] * localPreimageIndex w B

def EliminationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F), (∀ i k, w (B i k) ≤ 1) →
  ∃ (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : F) (B' : Matrix (Fin n) (Fin n) F),
    IsLocallyUnimodular w U ∧ IsLocallyUnimodular w V ∧ U * B * V = scalarBlockDiagonal d B' ∧
      ∀ i k, w (B' i k) ≤ 1

def LocalIndexDeterminantFormula : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F), B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (localPreimageIndex w B : ℝ) = (w B.det)⁻¹

def SquareMatrixGlobalIndexLowerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (B : Matrix (Fin n) (Fin n) F) (w : FinitePlace F) (G : AddSubgroup (Fin n → F)),
  (G : Set (Fin n → F)) = {a | (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1} →
  B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (w B.det)⁻¹ ≤ ((integralVectorSubgroup F n).addSubgroupOf G).index

def SinglePlaceMaximalMinorReduction : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (w : FinitePlace F), Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) → ∃ τ : Fin n → ι,
    ((Φ w * M).submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w ((Φ w * M).submatrix τ' id).det ≤ w ((Φ w * M).submatrix τ id).det) ∧
    restrictedAdmissibleVectors M Φ {w} =
      {a | (∀ r, w (((Φ w * M).submatrix τ id *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1}

def NonsingularMixedEmbeddingBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ((∀ w, (G w).det ≠ 0) → Ψ.det ≠ 0) ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, mixedIndexPlace p = w → |(Ψ *ᵥ mixedEmbeddingCoords F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def MinimaProductFromNonsingularEmbedding : Prop := NonsingularMixedEmbeddingBound → LatticeMinimaProductBound
def LocalIndexFormulaFromBlockReduction : Prop := ScalarLocalIndexFormula → LocalIndexUnimodularInvariance → LocalIndexBlockProduct →
  EliminationStatement → LocalIndexDeterminantFormula
def GlobalIndexBoundFromApproximation : Prop := SinglePlaceIntegralApproximation → LocalIndexDeterminantFormula →
    SquareMatrixGlobalIndexLowerBound
def SinglePlaceReductionFromMaximalMinor : Prop := InjectiveMatrixHasNonzeroMinor → MaximalMinorRowExpansion →
    SinglePlaceMaximalMinorReduction
def SinglePlaceBoundFromSquareMatrix : Prop := SinglePlaceMaximalMinorReduction → SquareMatrixGlobalIndexLowerBound →
    SinglePlaceIndexLowerBound

end ArithmeticCore.FixedDegree2
