/- Reading edition
Shows that every coordinate depth is strictly below n whenever all slot depths are at most
n.
-/

import P.Arithmetic.I.InfiniteDepthConstraintLatticeModel
import P.CoordinateModels.P.PairedShearsAndLogarithmicBudgets

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem level_lt_of_pos (hd : ∀ l, dep l ≤ n) (β : SignedDigitExpansion dep) : SignedDigitExpansion.depth3 β < n :=
    lt_of_lt_of_le β.2 (hd _)

end Weights

end ArithmeticCore.G
