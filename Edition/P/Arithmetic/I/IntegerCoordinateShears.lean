/- Reading edition
Defines pointwise transformations of integer families, coordinate shears adding weighted
source entries to target entries, and a condition ensuring distinct targets disjoint from
sources.
-/

import P.Arithmetic.F.FrobeniusParametersAndExceptionalPrimes
import P.Arithmetic.I.IndependentLevelApproximations
import P.Arithmetic.L.LocalArithmeticValues
import P.Arithmetic.I.InfiniteDepthConstraintLatticeModel

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible
    ArithmeticCore.E.IsAdmissibleZeta

def map_mem2 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → IntegerObservable) : τ → IntegerObservable :=
  fun β ω => φ (fun α => Z α ω) β
def coordinateShear2 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) :
    σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def SeparatedByPoints {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'

end ArithmeticCore.E.InfiniteDepthScaling
