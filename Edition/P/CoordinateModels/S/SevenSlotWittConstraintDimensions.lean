/- Reading edition
Interprets seven-slot Witt constraints as truncated annihilator submodules and defines a
normalized relative dimension using the rank increase from adjoining one submodule to
another.
-/

module
public import P.CoordinateModels.P.PrimeLatticeDistanceConstraints
public import P.CoordinateModels.W.WeightedWittCoordinatePolynomials

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels

def liftWittFamily (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : CoordinateFamily (ZMod (p ^ n))) :
    WittPolynomials.CoordinateFamily p (Fin 7) K :=
  WittPolynomials.integerWittPoint p K fun l => ((z l).val : ℤ)

def constraintSpace (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    Constraint (CoordinateFamily (ZMod (p ^ n))) → Submodule K (WittPolynomials.TruncatedDual p (WittPolynomials.sevenSlotDepth n) K N)
  | .t z T θ => WittPolynomials.truncatedAnnihilator p (WittPolynomials.sevenSlotDepth n) K N
      (WittPolynomials.translatedWeightAbove (WittPolynomials.sevenSlotDepth n) K (liftWittFamily p K z)
      (WittPolynomials.indicatorWeight2 T) (θ * N))
  | .c ω γ => WittPolynomials.truncatedAnnihilator p (WittPolynomials.sevenSlotDepth n) K N (WittPolynomials.weightBelow p
      (WittPolynomials.sevenSlotDepth n) K (fun l => (ω l : ℝ)) (γ * N))

def dimensionGain {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def normalizedConstraintDimension : ExpressionDistance := fun p _ n N x y =>
  dimensionGain (x.eval (constraintSpace p (PrimeCoordinates.PrimeFieldClosure p) n N)) (y.eval (constraintSpace p
      (PrimeCoordinates.PrimeFieldClosure p) n N)) /
    Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (WittPolynomials.TruncatedDual p
        (WittPolynomials.sevenSlotDepth n) (PrimeCoordinates.PrimeFieldClosure p) N)

end AuxiliaryTheory.CoordinateModels
