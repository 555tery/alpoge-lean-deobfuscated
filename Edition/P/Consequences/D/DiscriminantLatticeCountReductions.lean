/- Reading edition
Formulates how volume scaling, vertical slice estimates, Möbius inversion and a large
height tail bound yield an asymptotic count of primitive pairs with bounded signed
discriminant.
-/

module
public import P.Consequences.C.ConditionalDiscriminantCountingBounds

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

open StatementData MeasureTheory

def DiscriminantVolumeScaling : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    volume (signedDiscriminantRegion σ 1) ≠ ⊤ ∧ 0 < unitDiscriminantVolume σ ∧ unitDiscriminantVolume σ ≤ 1 ∧
    ∀ X : ℝ, 0 < X → (volume (signedDiscriminantRegion σ X)).toReal = unitDiscriminantVolume σ * X ^ ((5 : ℝ) / 6)

def DiscriminantVolumeTailBound : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 < X → X ≤ Z →
    volume {p : ℝ × ℝ | p ∈ signedDiscriminantRegion σ X ∧ Z < |p.1| ^ 3} ≤
      ENNReal.ofReal (X * Z ^ (-(1 : ℝ) / 6))

def VerticalSliceLatticeBound : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 0 ≤ X → ∀ A : ℤ,
    {B : ℤ | 0 < σ * discriminantForm A B ∧ ((σ * discriminantForm A B : ℤ) : ℝ) ≤ X}.Finite ∧
    |(({B : ℤ | 0 < σ * discriminantForm A B ∧ ((σ * discriminantForm A B : ℤ) : ℝ) ≤ X}.ncard : ℕ) : ℝ) -
      verticalSliceLength σ X A| ≤ 2

def SliceSumVolumeBound : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ),
        verticalSliceLength σ X A - (volume (truncatedDiscriminantRegion σ X Z)).toReal| ≤ 4 * X ^ ((1 : ℝ) / 2)

def TruncatedLatticeFiniteness : Prop := ∀ (σ : ℤ) (X Z : ℝ), (truncatedDiscriminantLattice σ X Z).Finite

def LatticePointVolumeErrorBound : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |(((truncatedDiscriminantLattice σ X Z).ncard : ℕ) : ℝ) - (volume (truncatedDiscriminantRegion σ X Z)).toReal| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + X ^ ((1 : ℝ) / 2))

def LatticeEstimateFromSlices : Prop := VerticalSliceLatticeBound → SliceSumVolumeBound → TruncatedLatticeFiniteness →
    LatticePointVolumeErrorBound

def PrimitiveLatticeMoebiusFormula : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 ≤ Z → ∀ M : ℕ, X < ((M : ℝ) + 1) ^ 12 →
    (({q : ℤ × ℤ | q ∈ truncatedDiscriminantLattice σ X Z ∧ IsMinimalPair q.1 q.2}.ncard : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 M, ArithmeticFunction.moebius d *
        (((truncatedDiscriminantLattice σ (X / (d : ℝ) ^ 12) (Z / (d : ℝ) ^ 12)).ncard : ℕ) : ℤ)

def MoebiusZetaTenTailBound : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 - 1 / zetaTen| ≤
      1 / (M : ℝ) ^ 9

def TruncatedPrimitiveAsymptotic : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 1 ≤ X →
    |(({q : ℤ × ℤ | q ∈ truncatedDiscriminantLattice σ X (X ^ 2) ∧ IsMinimalPair q.1 q.2}.ncard : ℕ) : ℝ) -
        unitDiscriminantVolume σ / zetaTen * X ^ ((5 : ℝ) / 6)| ≤
      (512 * unitDiscriminantVolume σ + 20) * X ^ ((2 : ℝ) / 3)

def TruncatedAsymptoticReduction : Prop :=
  DiscriminantVolumeScaling → DiscriminantVolumeTailBound → LatticePointVolumeErrorBound → TruncatedLatticeFiniteness →
      PrimitiveLatticeMoebiusFormula →
    MoebiusZetaTenTailBound → TruncatedPrimitiveAsymptotic

def PrimitiveDiscriminantTailFamily (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsMinimalPair q.1 q.2 ∧ 0 < σ * discriminantForm q.1 q.2 ∧
      ((σ * discriminantForm q.1 q.2 : ℤ) : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def DiscriminantTailFromLargeHeight : Prop := ∀ C : ℕ → ℕ, LargeHeightCountFamily C → PrimitiveDiscriminantTailFamily C

def FullDiscriminantCountReduction : Prop :=
  ∀ C : ℕ → ℕ, TruncatedPrimitiveAsymptotic → DiscriminantVolumeScaling → TruncatedLatticeFiniteness → PrimitiveDiscriminantTailFamily C →
    SignedDiscriminantCountFamily (discriminantErrorConstant C)

end ArithmeticResults.DiscriminantCounting
