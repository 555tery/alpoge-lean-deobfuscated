/- Reading edition
Defines reductions combining quartic height and arithmetic estimates into explicit cubic
bounds, recovering qualitative inequalities and preserving computability of the resulting
parameters.
-/

module
public import P.Arithmetic.E.ExplicitRootDifferenceHeightReduction
public import P.Arithmetic.E.ExplicitQuarticRootEstimates
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6.ExplicitInequalities2

open StatementData ArithmeticCore.UniformDegreeBound2 IsDedekindDomain NumberField Real Module Height

def CubicDiscriminantBoundFromQuartics2 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ, ExceptionalRootDifferenceHeightBound2 E C → QuarticExceptionalPolynomialDescent → QuarticRootFieldExistence → DiscriminantPrimeNormBound2 →
    RootConfigurationArithmeticBounds2 50400 → RootDifferenceHeightLowerBound2 9 → ExceptionalCubicDiscriminantBound2 (quarticDescentWeightBound E) (quarticDescentConstant C)

def CubicCoefficientFromDiscriminant2 : Prop :=
  ∀ E C : ℕ → ℕ, ExceptionalCubicDiscriminantBound2 E C →
    ExceptionalCubicCoefficientBound (fun m => E (2 * m + 1)) (fun m => 923521 * C (2 * m + 1) ^ 2)

def QualitativeDiscriminantBound : Prop := ∀ E C : ℕ → ℕ, ExceptionalCubicDiscriminantBound2 E C → ExceptionalCubicDiscriminantBound

def QualitativeCoefficientBound : Prop := ∀ E C : ℕ → ℕ, ExceptionalCubicCoefficientBound E C → ExceptionalCubicCoefficientBound2

def CubicParametersComputable : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, Computable (fun p : ℕ × ℕ × ℕ => E p.1 p.2.1 p.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) →
      Computable (cubicDiscriminantWeightBound E) ∧ Computable (cubicDiscriminantConstant C) ∧
        Computable (cubicCoefficientWeightBound E) ∧ Computable (cubicCoefficientConstant C)

end ArithmeticCore.Heights6.ExplicitInequalities2
