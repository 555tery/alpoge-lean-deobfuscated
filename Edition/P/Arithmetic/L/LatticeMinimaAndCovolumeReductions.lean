/- Reading edition
Defines admissible vector sets and successive minima conditions, then formulates
reductions connecting minor estimates, subgroup indices, lattice covolumes and logarithmic
bounds for minima.
-/

import P.Arithmetic.S.SuccessiveMinimaOverNumberFields
import P.Roth.F.FinitePlaceCongruenceLattice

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
def StandardMinimaBoundFromLattices : Prop := archimedeanSizePropertiesStatement → InjectiveMatrixHasNonzeroMinor →
    MaximalMinorRowExpansion → LatticeMinimaProductBound →
  AdmissibleLatticeCovolumeBound → DiscriminantErrorBound → StandardMinimaLogSumBound
def MinimaProductFromMixedEmbedding : Prop := MixedEmbeddingMatrixBound → LatticeMinimaProductBound
def LocalMinorCovolumeReduction : Prop := LocalLatticeDenominatorBound → AdmissibleSetsAreSubgroups →
  AdmissibleSubgroupIndexProperties → SinglePlaceIndexLowerBound → IndexProductBoundOnInsert → MixedEmbeddingCovolumeBound →
  AdmissibleLatticeCovolumeBound

end ArithmeticCore.FixedDegree2
