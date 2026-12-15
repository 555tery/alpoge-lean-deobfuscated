/- Reading edition
Defines compatibility of opposite filtrations across levels, cancellation for their sums
and an eventual lower grading bound on reduced sheared coordinates.
-/

import P.NumberFields.C.CrossLevelResidueFrameReductionsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def CrossLevelOppositeCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : GradingRep W.M),
    N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 1 : LevelVector p m)) → N.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) 1) →
    N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) → N'.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0) →
    Filtration2.CompatibleOppositePairs (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.down2 else N'.down2)

def CrossLevelSumCancellation : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (family10 : SampleDomain → ZMod (p ^ (m + 1))) (N N' : GradingRep W.M), c ≤ o →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 1 : LevelVector p m)) → N.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) 1) →
    N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) → N'.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0) →
    Filtration2.CancelsOnSteps (N'.up ⊞₂ N.up) (N'.down2 ⊞₂ N.down2)
      (S.G (indicatorWeight U) (o + 1) (o + 1) (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        coordForm ι (basisVector 1 : LevelVector p m) ω)))

def LowerGradingFiltrationBound : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (family10 : SampleDomain → ZMod (p ^ (m + 1))) (N' : GradingRep W.M), c ≤ o →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) → N'.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.PrimeFiltrationFamily p D c'
      (S.G (indicatorWeight U) (o + 1) (o + 1) (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        coordForm ι (basisVector 1 : LevelVector p m) ω)))

end ArithmeticCore.NumberFields.AuxiliaryEstimates
