/- Reading edition
Defines scalar heights and radicals, formulates basic height inequalities and specifies
reductions from normalized height identities and uniform zero-sum radical bounds.
-/

module
public import P.Roth.B.BivariateExponentGapStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def scalarHeight {K : Type} [Field K] [NumberField K] (a : K) : ℝ := formHeight2 ![a]

def unitTripleRadical {K : Type} [Field K] [NumberField K] (u w : K) : ℝ := logRadical2 ![1, u, w]

def scalarRadical {K : Type} [Field K] [NumberField K] (a : K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) /
    (Module.finrank ℚ K : ℝ)

def radicalConstantSup (A : ℕ → ℕ → ℕ → ℕ) (d k : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def NormalizedHeightIdentities : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (a : K),
    scalarHeight a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ)) ∧
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
    absoluteLogProjectiveHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ)

def ScalarHeightMulAddBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K),
    scalarHeight (a * b) ≤ scalarHeight a + scalarHeight b ∧
      scalarHeight (a + b) ≤ scalarHeight a + scalarHeight b + Real.log 2

def ScalarHeightIntPow : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (i : ℤ), scalarHeight (a ^ i) = |(i : ℝ)| * scalarHeight a

def CoordinateRatioHeightBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 →
    scalarHeight (x i / x j) ≤ absoluteLogProjectiveHeight x

def ScalarRadicalHeightBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K), a ≠ 0 → scalarRadical a ≤ 2 * scalarHeight a

def ScalarHeightProperties : Prop := ScalarHeightMulAddBounds ∧ ScalarHeightIntPow ∧ CoordinateRatioHeightBound ∧ ScalarRadicalHeightBound

def MulAddBoundsFromNormalization : Prop := NormalizedHeightIdentities → ScalarHeightMulAddBounds
def IntPowFromNormalization : Prop := NormalizedHeightIdentities → ScalarHeightIntPow
def RatioBoundFromNormalization : Prop := NormalizedHeightIdentities → CoordinateRatioHeightBound
def RadicalBoundFromNormalization : Prop := NormalizedHeightIdentities → ScalarRadicalHeightBound

def ZeroSumRadicalBoundTransfer (A : ℕ → ℕ → ℕ → ℕ) : Prop := UniformZeroSumRadicalBound A → BivariateExponentGapBound A

def ZeroSumRadicalTransferReduction : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, HeightProperties → MinimalVanishingSubsum →
    ZeroSumRadicalBoundTransfer A

end ArithmeticCore.Roth2.Subspace2
