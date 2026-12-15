/- Reading edition
Defines successive minima and lattice index estimates over number fields and combines
local matrix reduction and approximation hypotheses to obtain a single-place index bound.
-/

import P.NumberFields.C.CommonDenominatorHeightEstimates
import P.Arithmetic.P.PivotedMinorsAndCramerExpansion
import P.Roth.G.GreedyFlagsAndLatticeBoxBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open ArithmeticCore.One (lead)
open ArithmeticCore.NumberFields (fieldConstant2 IntegralScalingEstimates)
open StatementData (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

def integralLattice2 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}

def archimedeanSize (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)

def isAdmissibleLocalData (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)

def isSuccessiveMinimaBasis (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ integralLattice2 V Φ ∧ ∀ a ∈ integralLattice2 V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      archimedeanSize V (fun i => C i k) ≤ archimedeanSize V a
end Defs

def LocalLatticeDenominatorBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ integralLattice2 V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)

def boundedSizeFinitenessStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S →
  ∀ R : ℝ, {a | a ∈ integralLattice2 V Φ ∧ archimedeanSize V a ≤ R}.Finite

def existsMinimaBasisStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S → ∃ C, isSuccessiveMinimaBasis V Φ C

def archimedeanSizePropertiesStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (a : Fin s → F),
  (∀ (w : InfinitePlace F) l, w ((V *ᵥ a) l) ≤ archimedeanSize V a) ∧
    (Function.Injective V.mulVec → a ≠ 0 → 0 < archimedeanSize V a)

def minimaMonotoneStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (C : Matrix (Fin s) (Fin s) F), isSuccessiveMinimaBasis V Φ C →
  Monotone fun k => archimedeanSize V (fun i => C i k)

def minimaHeightBoundStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S → ∀ C, isSuccessiveMinimaBasis V Φ C → ∀ k,
  archimedeanSize V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * fieldConstant2 F)

def minimaLogSumBoundStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S → ∀ C, isSuccessiveMinimaBasis V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (archimedeanSize V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * fieldConstant2 F)

def integralityImpliesFiniteness : Prop := LocalLatticeDenominatorBound → boundedSizeFinitenessStatement
def finitenessImpliesMinimaBasis : Prop := boundedSizeFinitenessStatement → existsMinimaBasisStatement
def scalingImpliesMinimaHeightBound : Prop := IntegralScalingEstimates → minimaHeightBoundStatement

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open ArithmeticCore.NumberFields (fieldConstant2)
open ArithmeticCore.Roth2.Subspace2 (mixedEmbeddingCoords)
open Fintype (card)
open scoped Classical

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s n : ℕ}

def initialColumnMatrix (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    Matrix ι (Fin j) F :=
  (V * C).submatrix id (Fin.castLE j.is_le)

def StandardBasisRealizesMinima (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F) : Prop :=
  ∀ k : Fin n, Pi.single k 1 ∈ integralLattice2 M Φ ∧ ∀ a ∈ integralLattice2 M Φ,
    a ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {k' | k' < k}) →
      archimedeanSize M (Pi.single k 1) ≤ archimedeanSize M a

def coordWeight3 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (r : Fin n), w ((G w *ᵥ z) r)

def mixedIndexPlace : mixedEmbedding.index F → InfinitePlace F
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

variable (F n) in
def integralVectorSubgroup : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, IsIntegral ℤ (a k)}
  add_mem' ha hb k := (ha k).add (hb k)
  zero_mem' _ := isIntegral_zero
  neg_mem' ha k := (ha k).neg

def restrictedAdmissibleVectors (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
    (T : Finset (FinitePlace F)) : Set (Fin n → F) :=
  {a | (∀ w ∈ T, ∀ l, w (((Φ w * M) *ᵥ a) l) ≤ 1) ∧ ∀ w ∉ T, ∀ k, w (a k) ≤ 1}
end Defs

def AdmissibleSetsAreSubgroups : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)),
  (∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = integralLattice2 M Φ) ∧
    ∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = restrictedAdmissibleVectors M Φ T

def InitialColumnsRealizeMinima : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S → ∀ C, isSuccessiveMinimaBasis V Φ C →
  ∀ j : Fin (s + 1), isAdmissibleLocalData (initialColumnMatrix V C j) Φ S ∧ StandardBasisRealizesMinima (initialColumnMatrix V C j) Φ ∧
    ∀ k : Fin j, archimedeanSize (initialColumnMatrix V C j) (Pi.single k 1) =
      archimedeanSize V (fun i => C i (Fin.castLE j.is_le k))

def StandardMinimaLogSumBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData M Φ S → StandardBasisRealizesMinima M Φ →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) (τ : Fin n → ι), w (M.submatrix τ id).det ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k, Real.log (archimedeanSize M (Pi.single k 1)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * fieldConstant2 F)

def InjectiveMatrixHasNonzeroMinor : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι] (n : ℕ)
  (M : Matrix ι (Fin n) L), Function.Injective M.mulVec →
  ∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0

def MaximalMinorRowExpansion : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι]
  (w : AbsoluteValue L ℝ) (n : ℕ) (M : Matrix ι (Fin n) L),
  (∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0) → ∃ τ : Fin n → ι,
    (M.submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w (M.submatrix τ' id).det ≤ w (M.submatrix τ id).det) ∧
    ∀ l, ∃ c : Fin n → L, (∀ r, w (c r) ≤ 1) ∧ ∀ k, M l k = ∑ r, c r * M (τ r) k

def MixedEmbeddingMatrixBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, mixedIndexPlace p = w → |(Ψ *ᵥ mixedEmbeddingCoords F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def LatticeMinimaProductBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (Λ : Set (Fin n → F))
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F) (lam : Fin n → ℝ)
  (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
  0 < n → (∀ w, (G w).det ≠ 0) → LinearIndependent F x → Monotone lam → (∀ k, 0 ≤ lam k) →
  (∀ k, ∀ z ∈ Λ, z ∉ Submodule.span F (x '' {i | i < k}) → lam k ≤ coordWeight3 G z) →
  (∀ y ∈ L, ∃ z ∈ Λ, y = mixedEmbeddingCoords F n z) →
  (∏ k, lam k / (2 * n * 2 ^ n)) ^ finrank ℚ F ≤
    (∏ w : InfinitePlace F, w (G w).det ^ w.mult) * ZLattice.covolume L

def AdmissibleLatticeCovolumeBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData M Φ S → (∀ k, Pi.single k 1 ∈ integralLattice2 M Φ) →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ integralLattice2 M Φ, y = mixedEmbeddingCoords F n z) ∧
      ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)

def MixedEmbeddingCovolumeBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (Λ : AddSubgroup (Fin n → F)) (N : ℕ), 0 < N → integralVectorSubgroup F n ≤ Λ →
  (∀ a ∈ Λ, ∀ k, IsIntegral ℤ ((N : F) * a k)) →
  ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ Λ, y = mixedEmbeddingCoords F n z) ∧
    ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L *
      ((integralVectorSubgroup F n).addSubgroupOf Λ).index ≤
      Real.sqrt |(NumberField.discr F : ℝ)| ^ n

def SinglePlaceIndexLowerBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (G : AddSubgroup (Fin n → F)) (w : FinitePlace F) (o : ℝ),
  (G : Set (Fin n → F)) = restrictedAdmissibleVectors M Φ {w} → Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) →
  (∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o)) →
  Real.exp (-o) ≤ ((integralVectorSubgroup F n).addSubgroupOf G).index

def IndexProductBoundOnInsert : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)) (w : FinitePlace F) (G₁ G₂ G₃ : AddSubgroup (Fin n → F)),
  w ∉ T → (∀ v ∈ insert w T, ∀ i l, v ((Φ v * M) i l) ≤ 1) →
  (G₁ : Set (Fin n → F)) = restrictedAdmissibleVectors M Φ T → (G₂ : Set (Fin n → F)) = restrictedAdmissibleVectors M Φ {w} →
  (G₃ : Set (Fin n → F)) = restrictedAdmissibleVectors M Φ (insert w T) →
  ((integralVectorSubgroup F n).addSubgroupOf G₃).index ≠ 0 →
  ((integralVectorSubgroup F n).addSubgroupOf G₁).index * ((integralVectorSubgroup F n).addSubgroupOf G₂).index ≤
    ((integralVectorSubgroup F n).addSubgroupOf G₃).index

def AdmissibleSubgroupIndexProperties : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S T : Finset (FinitePlace F)) (G G' : AddSubgroup (Fin n → F)),
  isAdmissibleLocalData M Φ S → (∀ k, Pi.single k 1 ∈ integralLattice2 M Φ) →
  (G : Set (Fin n → F)) = integralLattice2 M Φ → (G' : Set (Fin n → F)) = restrictedAdmissibleVectors M Φ T →
  integralVectorSubgroup F n ≤ G' ∧ G' ≤ G ∧ ((integralVectorSubgroup F n).addSubgroupOf G).index ≠ 0

def DiscriminantErrorBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ), 0 < n → n ≤ m →
  n / 2 * Real.log |(NumberField.discr F : ℝ)| + finrank ℚ F * n * Real.log (2 * n * n * 2 ^ n) ≤
    finrank ℚ F * (2 * (m + 1) ^ 2 * fieldConstant2 F)

def MinimaBoundFromInitialColumns : Prop := InitialColumnsRealizeMinima → StandardMinimaLogSumBound → minimaLogSumBoundStatement
def StandardMinimaBoundFromLattices : Prop := archimedeanSizePropertiesStatement → InjectiveMatrixHasNonzeroMinor → MaximalMinorRowExpansion → LatticeMinimaProductBound →
  AdmissibleLatticeCovolumeBound → DiscriminantErrorBound → StandardMinimaLogSumBound
def MinimaProductFromMixedEmbedding : Prop := MixedEmbeddingMatrixBound → LatticeMinimaProductBound
def LocalMinorCovolumeReduction : Prop := LocalLatticeDenominatorBound → AdmissibleSetsAreSubgroups →
  AdmissibleSubgroupIndexProperties → SinglePlaceIndexLowerBound → IndexProductBoundOnInsert → MixedEmbeddingCovolumeBound →
  AdmissibleLatticeCovolumeBound

end ArithmeticCore.FixedDegree2

end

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
def GlobalIndexBoundFromApproximation : Prop := SinglePlaceIntegralApproximation → LocalIndexDeterminantFormula → SquareMatrixGlobalIndexLowerBound
def SinglePlaceReductionFromMaximalMinor : Prop := InjectiveMatrixHasNonzeroMinor → MaximalMinorRowExpansion → SinglePlaceMaximalMinorReduction
def SinglePlaceBoundFromSquareMatrix : Prop := SinglePlaceMaximalMinorReduction → SquareMatrixGlobalIndexLowerBound → SinglePlaceIndexLowerBound

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2

theorem single_place_index_bound_of_reduction (hA : SinglePlaceIntegralApproximation) (hP : ScalarLocalIndexFormula)
    (hU : LocalIndexUnimodularInvariance) (hB : LocalIndexBlockProduct) (hE : EliminationStatement)
    (hBaseStep9 : LocalIndexFormulaFromBlockReduction) (hAStep3 : GlobalIndexBoundFromApproximation) (hIM : InjectiveMatrixHasNonzeroMinor)
    (hInput51 : MaximalMinorRowExpansion) (hIMStep : SinglePlaceReductionFromMaximalMinor) (hFinal40 : SinglePlaceBoundFromSquareMatrix) :
    SinglePlaceIndexLowerBound :=
  hFinal40 (hIMStep hIM hInput51) (hAStep3 hA (hBaseStep9 hP hU hB hE))

theorem minima_product_of_strong_embedding (hF : NonsingularMixedEmbeddingBound) (hB : MinimaProductFromNonsingularEmbedding) :
    MinimaProductFromMixedEmbedding :=
  fun _ => hB hF

end ArithmeticCore.FixedDegree2
