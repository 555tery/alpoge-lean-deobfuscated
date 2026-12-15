/- Reading edition
Defines computability requirements for several derived bounds and the implication from
explicit constants to a height estimate for vanishing power sums.
-/

module
public import P.Roth.S.SimultaneousApproximationStatements
public import P.Roth.P.PolynomialApproximationEstimates
public import P.Roth.U.UnitEquationAndIntegerRadicalReductions
public import P.Roth.E.ExponentialZeroHeightBoundParameters
public import P.Roth.Z.ZeroSumProximityAndBoundDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def RecursiveMaxBoundComputable : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => linearFormRecursiveBound (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def ApproximationBoundComputable : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => simultaneousApproximationConstant (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def PolynomialBoundComputable : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => rootApproximationConstant (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def ImportedKappa40Computable : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => kappa40_2 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def BinaryAndUnaryBoundsComputable : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    (Computable fun p : ℕ × ℕ => unitEquationBoundConstant (fun n d t => A (n, d, t)) p.1 p.2) ∧
      Computable fun n : ℕ => integerRadicalBoundConstant (fun n d t => A (n, d, t)) n

def RecBoundComputable : Prop :=
  ∀ (A : ℕ × ℕ × ℕ → ℕ) (c1_2 : ℕ → ℕ), Computable A → Computable c1_2 →
    Computable fun p : ℕ × ℕ × ℕ => exponentialZeroBoundConstant (fun n d t => A (n, d, t)) c1_2 p.1 p.2.1 p.2.2

def PowerSumEstimateOfExplicitConstant : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, UniformZeroSumRadicalBound A → VanishingSumRatioHeightBound A

end ArithmeticCore.Roth2.Subspace2
