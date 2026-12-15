/- Reading edition
Defines a modular lattice of global and local submodule pairs, canonical lifts, relative
indices, logarithmic summability conditions, and lifted convolution.
-/

import P.NumberFields.L.LocalFiltrationAndBusemannEstimatesPart2
import P.NumberFields.B.BoxDefectStatementsPart2
import P.Auxiliary.W.WeightedFrobeniusConvolutionBound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.BoxBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

abbrev LocalLiftPair (A : LocalExpansionData) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit

instance (A : LocalExpansionData) : IsModularLattice (LocalLiftPair A) where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

variable {A : LocalExpansionData}

def canonicalLift (S : A.M.Sub Unit) : LocalLiftPair A := (S, fun ℓ => A.B.placeImage ℓ S)

namespace LocalLiftPair

def index (a : LocalLiftPair A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ a.1) (a.2 ℓ)

structure Good (a : LocalLiftPair A) : Prop where
  word : A.Generated a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.placeImage ℓ a.1
  fin : LogSummable (index a)

end LocalLiftPair

def liftedConvolution (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : LocalLiftPair A :=
  LatticeConvolution.conv r (fun j => canonicalLift (Y j)) (fun j => canonicalLift (Z j)) i

end ArithmeticCore.NumberFields.BoxEstimates.BoxBounds
