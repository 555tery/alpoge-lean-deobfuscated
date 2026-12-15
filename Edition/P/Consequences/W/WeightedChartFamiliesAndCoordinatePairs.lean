/- Reading edition
Defines weighted families of coordinates and derivations, their chart transformations and
determinant hypotheses, and the associated reindexed coordinate pairs.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements
public import P.Consequences.N.NonzeroGeneratingCoordinates
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalHeightBoundStatement
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

structure WeightedCopyFamily (r p : ℕ) (γ K : Type) [Field K] [CharZero K] where
  W : γ ⊕ Fin (r + 1) → K
  U : Finset γ
  T : Finset (Fin (r + 1))
  D : T → Derivation ℚ K K
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  o : Fin (r + 1)
  q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ
  J : Option T → T → Fin p

namespace WeightedCopyFamily
variable {r p : ℕ} {γ K : Type} [Field K] [CharZero K] (X : WeightedCopyFamily r p γ K)

def v : X.U ⊕ X.T → K := Sum.elim (fun j => X.W (.inl j)) fun t => X.W (.inr t)

def coord5 (l : Fin (r + 1)) : K := X.W (.inr l)

def filtration (i : Fin p) (t : X.T) : K := ∑ l, aeval X.W (X.q i X.o l) * X.D t (X.coord5 l)

def f (s : Option X.T) : K := (Matrix.of fun t t' : X.T => X.filtration (X.J s t) t').det

structure satisfiesStageHypotheses [Fintype γ] (g : ℕ) : Prop where
  card_le : Fintype.card γ + r + p + 1 ≤ g
  genTop : gen X.W = ⊤
  indep : AlgebraicIndependent ℚ X.v
  size : ∀ i, AlgOfSize2 g X.v (X.W i)
  dual : ∀ t, (∀ j, X.D t (X.W (.inl j)) = 0) ∧ ∀ t' : X.T, X.D t (X.coord5 t') = if t = t' then 1 else 0
  bounded : ∀ i b l, Bounded2 g (X.q i b l)
  coordOrigin : X.coord5 X.o = 1
  chart2 : ∀ b, X.coord5 b ≠ 0 → (∀ l ∈ X.Λ b, X.coord5 l ≠ 0) ∧ ∀ i t, X.filtration i t = chartLogDifferential (X.Λ b) b X.coord5
    (fun l => aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.coord5 j / X.coord5 b) (X.q i b l)) (X.D t)
  denomNeZero : X.f none ≠ 0
  jacobian : (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)).det ≠ 0

def ratio_const_of_sq_eq (b l : Fin (r + 1)) : K := X.coord5 l / X.coord5 b

def coeff (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : K :=
  aeval (Sum.elim (fun j => X.W (.inl j)) (X.ratio_const_of_sq_eq b)) (X.q i b l)

def shiftedRatio3 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + X.ratio_const_of_sq_eq b l else X.ratio_const_of_sq_eq b l

def lossWeight (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∈ X.Λ b then 1 else X.shiftedRatio3 b ε l

def eventual_base_mem (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → K :=
  Sum.elim (fun j => X.W (.inl j)) fun t => X.shiftedRatio3 b ε (φ t)

open Classical in
def IsAdaptedDerivationBasis (shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Prop :=
  (∀ j a, shiftDerivation (.inl j) (X.v a) = if a = .inl j then 1 else 0) ∧ ∀ t, shiftDerivation (.inr t) = X.D t

variable {F : Type} [Field F]

def specializedRatio (x : Fin (r + 1) → F) (b l : Fin (r + 1)) : F := x l / x b

def specializedCoeff (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : F :=
  aeval (Sum.elim c (specializedRatio x b)) (X.q i b l)

def specializedShiftedRatio (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + specializedRatio x b l else specializedRatio x b l

def specializedWeight (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∈ X.Λ b then 1 else X.specializedShiftedRatio x b ε l

def specializedChartTuple (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool)
    (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → F :=
  Sum.elim (fun j => c j) fun t => X.specializedShiftedRatio x b ε (φ t)

section Pair
variable [Fintype γ] {g : ℕ}

abbrev pairCoords : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) → K := CoordinateHeightReduction.paddedCoordinates X.W

def index (a : X.U ⊕ X.T) : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) :=
  (Fintype.equivFin (γ ⊕ Fin (r + 1)) (Sum.map Subtype.val Subtype.val a)).succ

def pair2 (hX : X.satisfiesStageHypotheses g) (shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : StatementData.Pair where
  K := K
  M := Fintype.card (γ ⊕ Fin (r + 1))
  x := X.pairCoords
  x_zero := by simp [CoordinateHeightReduction.paddedCoordinates]
  x_ne b h := by
    induction b using Fin.cases with
    | zero => simp [CoordinateHeightReduction.paddedCoordinates] at h
    | succ b => exact CoordinateHeightReduction.nonzero_entry_ne_zero X.W _ (by simpa [CoordinateHeightReduction.paddedCoordinates] using h)
  auxProof := (CoordinateHeightReduction.adjoin_padded_coordinates_eq_gen X.W).trans hX.genTop
  n := Fintype.card (X.U ⊕ X.T)
  shiftDerivation := shiftDerivation.reindex (Fintype.equivFin _)
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def pairCoordIndex (hX : X.satisfiesStageHypotheses g) (shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin (X.pair2 hX shiftDerivation).n → Fin ((X.pair2 hX shiftDerivation).M + 1) :=
  fun i => X.index ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

def pairChartTuple (hX : X.satisfiesStageHypotheses g) (shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : Fin (X.pair2 hX shiftDerivation).n → (X.pair2 hX shiftDerivation).K :=
  fun i => X.eventual_base_mem b ε φ ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

end Pair

end WeightedCopyFamily

end ArithmeticResults.LogCotangent2.LocalHeightBoundStatement
