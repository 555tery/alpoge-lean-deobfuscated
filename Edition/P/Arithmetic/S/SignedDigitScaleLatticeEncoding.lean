/- Reading edition
Defines stage data indexed by signed digit coordinates, sheared coordinate assignments and
weights, and lattice expressions encoding constraints, then evaluates constraint
expressions into subspaces through frame steps at a given scale.
-/

import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.P.PrimeLatticeDistanceConstraints
import P.CoordinateModels.S.SpreadPredicateForFrames

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open AuxiliaryTheory.CoordinateModels (LatticeExpression ExponentVector InfiniteDepthScaling)

section CoordinateDepths
variable {ι : Type} (dep : ι → ℕ)

abbrev SignedDigitExpansion : Type := CoordinateModels.WittPolynomials.CoordIndex dep

def SignedDigitExpansion.slot {dep : ι → ℕ} (β : SignedDigitExpansion dep) : ι := β.1.1

def SignedDigitExpansion.depth3 {dep : ι → ℕ} (β : SignedDigitExpansion dep) : ℕ := β.1.2

abbrev IsPlaneNorm : Type := SignedDigitExpansion dep × Bool

def survives {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : IsPlaneNorm dep → M) : IsPlaneNorm dep → M
  | (β, false) => E (β, false) + y (SignedDigitExpansion.slot β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : SignedDigitExpansion dep → ℝ≥0) : IsPlaneNorm dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = SignedDigitExpansion.depth3 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def o097893 [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : SignedDigitExpansion dep =>
    SignedDigitExpansion.slot β ∈ T).card

structure StageDatum (V : Type) where
  y : V
  s : SignedDigitExpansion dep → ℝ≥0
  t : SignedDigitExpansion dep → ℝ≥0
  β : ℝ

variable {dep}

def StageDatum.map {V V' : Type} (f : V → V') (x : StageDatum dep V) : StageDatum dep V' := ⟨f x.y, x.s, x.t, x.β⟩

def stageSubspace [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p}
    {n : ℕ} (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n) (E : IsPlaneNorm dep →
        PrimeCoordinates.SampleDomain → ZMod (p ^ n)) (σ : ℝ)
    (x : StageDatum dep (ι → ZMod (p ^ n))) : W.M.Sub Unit :=
  (ζ (survives dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def mapConstraint {V V' : Type} (f : V → V') : Constraint ι V → Constraint ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace InfiniteDepthScaling
variable (dep) (s : InfiniteDepthScaling) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

def volume3 (β : SignedDigitExpansion dep) (α : ℝ) : StageDatum dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def cut2 (ω : ι → ℝ≥0) (γ : ℝ) : StageDatum dep V := ⟨0, 0, fun β => ω (SignedDigitExpansion.slot β), γ * s.N⟩

def controlled_approx_of_same_point (z : V) (T : Finset ι) (θ : ℝ) : StageDatum dep V :=
  ⟨z, fun β => if SignedDigitExpansion.slot β ∈ T then 1 else 0, 0, o097893 dep T * s.A - θ * s.N⟩

def slotCell (β : SignedDigitExpansion dep) : LatticeExpression (StageDatum dep V) :=
    .atom (volume3 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def M : LatticeExpression (StageDatum dep V) :=
  match (Finset.univ : Finset (SignedDigitExpansion dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .infList (slotCell dep s β) (l.map (slotCell dep s))

def CoordPolynomial : LatticeExpression (StageDatum dep V) :=
  M dep s ⊓ .joinExpressions (.atom (cut2 dep s 1 1)) ((Finset.univ : Finset (SignedDigitExpansion dep)).toList.map fun β =>
    .atom (volume3 dep β (s.A + s.ε * s.N)))

def S : Constraint ι V → LatticeExpression (StageDatum dep V)
  | .t z T θ => (M dep s ⊓ .atom (controlled_approx_of_same_point dep s z T θ)) ⊔ CoordPolynomial dep s
  | .c ω γ => (M dep s ⊓ .atom (cut2 dep s ω γ)) ⊔ CoordPolynomial dep s

end InfiniteDepthScaling

end CoordinateDepths

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

def evalConstraintExpr (s : InfiniteDepthScaling) (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n)
    (E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : LatticeExpression (Constraint ι V)) : W.M.Sub Unit :=
  (x.compose_sum fun a => InfiniteDepthScaling.S dep s (mapConstraint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (stageSubspace ζ E σ)

end Mod

end ArithmeticCore.G
