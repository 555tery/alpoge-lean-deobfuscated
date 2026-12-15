import RationalAbc.LocalEstimate.Translation

/-!
# Two readings of a lattice expression

Each leaf prescribes either vanishing at a point or a strict weight cutoff.
Read the expression first inside the space of polynomials of weight below N,
then in the ambient space with a cutoff at every leaf. Both interpretations
reverse the lattice operations since the constraints describe annihilators.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M41727 · lines 13–19
inductive LatticeExpression (α : Type)
  | atom (a : α)
  | sup (x y : LatticeExpression α)
  | inf (x y : LatticeExpression α)

namespace LatticeExpression
variable {α β : Type}

-- Project 11 · P.M41727 · lines 26–30
def bind (f : α → LatticeExpression β) : LatticeExpression α → LatticeExpression β
  | atom a => f a
  | sup x y => sup (x.bind f) (y.bind f)
  | inf x y => inf (x.bind f) (y.bind f)

def map (f : α → β) (x : LatticeExpression α) : LatticeExpression β := x.bind fun a => atom (f a)

end LatticeExpression

-- Project 11 · P.M56484 · lines 15–17
inductive Constraint (ι V : Type)
  | atPoint (z : V) (T : Finset ι) (θ : ℝ)
  | weightCut (ω : ι → ℝ≥0) (γ : ℝ)

-- Project 11 · P.M35199 · lines 33–44
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

def truncatedConstraint : Constraint ι V → Submodule (PrimeFieldClosure p) (truncatedSpace p dep (PrimeFieldClosure p) N)
  | .atPoint z T θ => (translatedWeightAbove dep _ (integerWittPoint p _ (y z)) (indicatorWeight T) (θ * N)).comap
      (truncatedSpace p dep (PrimeFieldClosure p) N).subtype
  | .weightCut ω γ => (weightBelow p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap
      (truncatedSpace p dep (PrimeFieldClosure p) N).subtype

def truncatedConstraints : LatticeExpression (Constraint ι V) →
    Submodule (PrimeFieldClosure p) (truncatedSpace p dep (PrimeFieldClosure p) N)
  | .atom a => truncatedConstraint p dep N y a
  | .sup x x' => truncatedConstraints x ⊓ truncatedConstraints x'
  | .inf x x' => truncatedConstraints x ⊔ truncatedConstraints x'
end

variable {ι V : Type}

-- Project 11 · P.M67108 · lines 29–31
def rescaleConstraint (e : ℝ) : Constraint ι V → Constraint ι V
  | .atPoint z T θ => .atPoint z T ((1 - e) * θ - e)
  | .weightCut ω γ => .weightCut ω ((1 - e) * γ + e)

-- Project 11 · P.M38138 · lines 48–50
def mapPoint {V V' : Type} (f : V → V') : Constraint ι V → Constraint ι V'
  | .atPoint z T θ => .atPoint (f z) T θ
  | .weightCut ω γ => .weightCut ω γ

-- Project 11 · P.M31216 · lines 114–116
def adjustThreshold (e : ℝ) : Constraint ι (ι → ℤ) → Constraint ι (ι → ℤ)
  | .atPoint z T θ => .atPoint z T (θ + e)
  | .weightCut ω γ => .weightCut ω (γ - e)

variable [DecidableEq ι]

-- Project 11 · P.M31216 · lines 117–122
def cutoffConstraints (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N N' : ℝ) :
    LatticeExpression (Constraint ι (ι → ℤ)) →
      Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) dep)
  | .atom (.atPoint z T θ) =>
      translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) z) (indicatorWeight T) (θ * N) ⊓
        weightBelow p dep (PrimeFieldClosure p) 1 N'
  | .atom (.weightCut ω γ) =>
      weightBelow p dep (PrimeFieldClosure p) (fun l => (ω l : ℝ)) (γ * N) ⊓
        weightBelow p dep (PrimeFieldClosure p) 1 N'
  | .sup x y => cutoffConstraints p dep N N' x ⊓ cutoffConstraints p dep N N' y
  | .inf x y => cutoffConstraints p dep N N' x ⊔ cutoffConstraints p dep N N' y

end RationalAbcReading.LocalEstimate
