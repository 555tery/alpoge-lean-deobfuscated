/- Reading edition
Defines the paired mass difference, an exact interpolation Gram lower bound, and
projective filtration witnesses controlling degrees and fibers of row shears.
-/

import P.NumberFields.O.OddPrimeOrbitWordEstimateConditionsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

def pairedMassDifference (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (mass2 n κ (fun j => a (top β, j)) - mass2 n κ fun j => a (bot β, j))

def ExactRowInterpolationGramBound (ξ : WittFrameCombination W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) a (top bot : B →
        σ) (k : ℕ) (N : Fin k → ℤ) (s : ResidueClosureWittVectors p),
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → Function.Injective (Sum.elim top bot) →
    (∀ β, InterlacingTails (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : ResidueClosureWittVectors p))) →
    k * norm2 (ξ Z w a) ^ 2 - pairedMassDifference κ top bot a ≤
      pairing2 (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) (fun v =>
          ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) (wittResiduePoint s))
        (ξ Z (inverseBasisMatrix top bot s w) a)

structure SaturatedRowWitness (ξ : WittFrameCombination W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (top bot : B →
        σ) {k : ℕ} (N : Fin k → ℤ) (s : ResidueClosureWittVectors p)
    (a b : σ × Fin n → ℝ≥0) (c : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2
        (PrimeCoordinates.PrimeFieldClosure p) p) W.M) : Prop where
  fin : c.HasFiniteDegree2
  fib : c.eval2 (wittResiduePoint s) = ξ Z (inverseBasisMatrix top bot s w) b
  generic2 : ∀ᶠ t in cofinite, c.eval2 (t : PrimeCoordinates.PrimeFieldClosure p) =
      ξ Z (inverseBasisMatrix top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, pairing2 (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a)
      (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) b) -
      pairedMassDifference κ top bot b ≤ ∑ v, c.localPairing (residueProjectivePoint (N v : ZMod p))
          (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) - c.degree4

def ExactRowWitnessExistence (ξ : WittFrameCombination W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) a (top bot : B →
        σ) (k : ℕ) (N : Fin k → ℤ) (s : ResidueClosureWittVectors p),
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → Function.Injective (Sum.elim top bot) →
    (∀ β, InterlacingTails (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : ResidueClosureWittVectors p))) → ∃ c, SaturatedRowWitness ξ κ Z w top bot N s a a c

def rowShear {A σ : Type} [DecidableEq σ] (α γ : σ) (t : ResidueClosureWittVectors p) (w :
    Matrix σ A (ResidueClosureWittVectors p)) : Matrix σ A (ResidueClosureWittVectors p) :=
  inverseBasisMatrix (fun _ : Unit => α) (fun _ => γ) t w

structure GenericFiberPairingData (ξ : WittFrameCombination W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (α γ : σ) (e : σ × Fin n →
        ℝ≥0) (F : Finset (PrimeCoordinates.PrimeFieldClosure p))
    (c : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2
        (PrimeCoordinates.PrimeFieldClosure p) p) W.M) : Prop where
  fin : c.HasFiniteDegree2
  dg : c.degree4 ≤ mass2 n κ (fun j => e (α, j)) - mass2 n κ fun j => e (γ, j)
  fib : ∃ B : Finset (PrimeCoordinates.PrimeFieldClosure p), Disjoint B F ∧ ∀ t : PrimeCoordinates.PrimeFieldClosure p,
      t ∉ B → ∀ t' : ResidueClosureWittVectors p, t'.coeff 0 = t →
    c.eval2 (t : PrimeCoordinates.PrimeFieldClosure p) = ξ Z (rowShear α γ t' w) e ∧
      norm2 (ξ Z w e) ^ 2 ≤ c.localPairing (t : PrimeCoordinates.PrimeFieldClosure p) (ξ Z (rowShear α γ t' w) e)

def restrictPairWeights {σ : Type} [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∨ x.1 = γ then a x else 0

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
