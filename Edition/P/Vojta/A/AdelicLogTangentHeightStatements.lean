/- Reading edition
Defines local logarithmic tangent bounds, relative determinant heights, dual vectors and
short bases, and formulates height comparisons and exceptional prime estimates.
-/

module
public import P.Arithmetic.T.TangentHeightGapStatements
public import P.Vojta.R.RationalPlacesVolumeExcessReduction
public import P.Vojta.A.ArithmeticHeightConjectureForms

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.One ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

section
variable {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]

def WittCoeffFiltrationBound2 (w : Option Nat.Primes) (ε : ℝ) (x u : ι → ℚ) : Prop :=
  w.elim (∀ l, placeNorm none (u l / x l) ≤ ε) fun q => HasPadicCorrection q x u

def DeterminantDecayBound (x : ι → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (G : ℝ) : Prop :=
  ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧ G ≤ ∑ᶠ w, o w ∧ ∀ w (C' : Matrix β κ ℚ) (C : Matrix β β ℚ),
    (∀ a, WittCoeffFiltrationBound2 w 1 x ((C' * V + C * U) a)) → placeNorm w C.det ≤ Real.exp (-o w)

def IsBoundedTangentFunctional (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) (θ : κ → ℚ) : Prop :=
  ∀ w c, WittCoeffFiltrationBound2 w 1 x (c ᵥ* V) → placeNorm w (c ⬝ᵥ θ) ≤ w.elim ε fun _ => 1

def HasShortTangentFunctional (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop := ∃ θ, θ ≠ 0 ∧ IsBoundedTangentFunctional x V ε θ

def HasShortTangentBasis (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop :=
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ ∀ w i, WittCoeffFiltrationBound2 w ε x ((e * V) i)

def ratioMinorMatrix {F : Type} [Field F] (x : ι → F) (V : Matrix κ ι F) (I : κ → ι) : Matrix κ κ F :=
  Matrix.of fun a b => V a (I b) / x (I b)
end

def emptyRowMatrix (ι : Type) : Matrix Empty ι ℚ := 0

def RationalLogTangentMatrixBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → ℚ), (∀ l, x l ≠ 0) →
  (∃ M : Option Nat.Primes → Matrix ι ι ℚ, (Set.range M).Finite ∧ ∀ w, (M w).det ≠ 0 ∧
    ∀ u, WittCoeffFiltrationBound2 w 1 x u ↔ ∀ l, placeNorm w ((u ᵥ* M w) l) ≤ 1) ∧
  ∀ w ε u, (WittCoeffFiltrationBound2 w ε x u → ∀ l, (placeNorm w (x l) ≤ 1 → placeNorm w (u l) ≤ w.elim ε fun _ => 1) ∧
      placeNorm w (u l / x l) ≤ w.elim ε fun q => ((q : ℕ) : ℝ)) ∧
    ((∀ l, placeNorm w (u l / x l) ≤ 1) → WittCoeffFiltrationBound2 w 1 x u)

def ValuationAdaptedLogJacobian : Prop := ∀ (F ι κ : Type) [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ)
  (x : ι → F) (V : Matrix κ ι F), (∀ l, x l ≠ 0) → LinearIndependent F V.row →
    ∃ I, (ratioMinorMatrix x V I).det ≠ 0 ∧ ∀ a l, w (((ratioMinorMatrix x V I)⁻¹ * V) a l / x l) ≤ 1

def RelativeTangentHeightTransfer : Prop := (∀ (ι ι' κ κ' β β' : Type) [Fintype κ] [Fintype κ'] [Fintype β] [Fintype β'] [DecidableEq β]
    [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ)
    (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ) (R : Matrix β' β' ℚ) (e : β' ≃ β) (G G' : ℝ), G' ≤ G →
    V'.submatrix id j = P * V → U'.submatrix id j = Q * V + R * U.submatrix e id → R.det ≠ 0 →
      DeterminantDecayBound (x' ∘ j) V U G → DeterminantDecayBound x' V' U' G') ∧
  ∀ (ι κ : Type) [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ),
    (DeterminantDecayBound x V (emptyRowMatrix ι) G ↔ G ≤ 0) ∧ (DeterminantDecayBound x (emptyRowMatrix ι) V G → HasHeightGap x V G)

def RelativeTangentHeightAdditivityBound : Prop := ∀ (ι κ μ β : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
  (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ) (G G' : ℝ), (∀ l, x l ≠ 0) →
  LinearIndependent ℚ (fromRows (fromRows V W) U).row → DeterminantDecayBound x (fromRows V W) U G → DeterminantDecayBound x V W G' →
    DeterminantDecayBound x V (fromRows W U) (G + G' - 4 * (card κ + card μ + card β + 1 : ℕ) ^ 2)

def RelativeHeightFromBilinearBound : Prop := ∀ (ι κ β : Type) [Fintype κ] [Fintype β] [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ)
  (U : Matrix β ι ℚ) (B : Matrix β β ℚ) (b : Option Nat.Primes → ℝ), B.det ≠ 0 → (Function.support b).Finite →
  (∀ w c c' y y', WittCoeffFiltrationBound2 w 1 x (c ᵥ* V + y ᵥ* U) → WittCoeffFiltrationBound2 w 1 x (c' ᵥ* V + y' ᵥ* U) →
    placeNorm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (b w)) → DeterminantDecayBound x V U (-(card β / 2 * ∑ᶠ w, b w) - card β ^ 2)

def SmallCombinationOrRowTransform : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ),
  (∀ l, x l ≠ 0) → LinearIndependent ℚ V.row → 0 < ε → HasShortTangentFunctional x V ε ∨ HasShortTangentBasis x V (12 ^ card κ / ε)

def TangentFunctionalHeightBound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ)
  (G Λ : ℝ), (∀ l, x l ≠ 0) → 0 ≤ Λ → IsBoundedTangentFunctional x V (Real.exp Λ) θ → ¬ DeterminantDecayBound x (emptyRowMatrix ι) V G → ∀ I,
  (ratioMinorMatrix x V I).det ≠ 0 → logHeight ((ratioMinorMatrix x V I)⁻¹ *ᵥ θ) ≤ G + 2 * ∑ l, logHeight₁ (x l) + Λ + card κ ^ 2

def ExceptionalPrimeValuationBound : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℚ) (R : ℕ), ∃ S : Finset Nat.Primes,
  (∀ q ∉ S, ∀ l, |padicValRat q (x l)| ≤ R) ∧ R * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * ∑ l, logHeight₁ (x l)

def ProjectiveLevelTransferFacts : Prop := stages2.ProductFormulaProperties → RelativeTangentHeightTransfer
def DeterminantBoundStatement : Prop := stages2.ProductFormulaProperties → RationalLogTangentMatrixBounds → RelativeTangentHeightAdditivityBound
def PairingDeterminantBound : Prop := stages2.ProductFormulaProperties → RelativeHeightFromBilinearBound
def SmallCombinationOrRowTransformReduction : Prop := stages2.ProductFormulaProperties → PadicMatrixStatement → RationalLogTangentMatrixBounds → ValuationAdaptedLogJacobian → SmallCombinationOrRowTransform
def RationalHeightTransfer : Prop := stages2.ProductFormulaProperties → RationalLogTangentMatrixBounds → TangentFunctionalHeightBound

end ArithmeticCore.V.AtlasAssembly
