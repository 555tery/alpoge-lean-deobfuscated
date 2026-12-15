import RationalAbc.LocalEstimate.Congruence
import RationalAbc.LocalEstimate.Constraints

/-!
# Transfer constraints to congruent integer points

The two threshold adjustments cancel at each leaf. At point constraints we
also use congruence in every active slot. Intersections pass to the target
componentwise, while sums use the universal property of the supremum.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M57609 · lines 94–97
def CongruentPointsTransfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : LatticeExpression (Constraint ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ truncatedConstraints p dep ((1 - e) * N) y K,
    F.1 ∈ cutoffConstraints p dep N ((1 - e) * N)
      (((K.map (rescaleConstraint e)).map (mapPoint y')).map (adjustThreshold e))

-- Project 11 · P.M13441 · lines 8–36
theorem transfer_congruent_points : CongruentPointsTransfer := by
  intro p _ ι V _ _ dep N e y y' K hy
  suffices h : truncatedConstraints p dep ((1 - e) * N) y K ≤
      (cutoffConstraints p dep N ((1 - e) * N)
        (((K.map (rescaleConstraint e)).map (mapPoint y')).map (adjustThreshold e))).comap
        (truncatedSpace p dep (PrimeFieldClosure p) ((1 - e) * N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | atPoint z T θ =>
      intro F hF
      have h := congruent_point_mono p dep (y z) (y' z) T T (θ * ((1 - e) * N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) (y' z))
        (indicatorWeight T) (((1 - e) * θ - e + e) * N)
      rw [show ((1 - e) * θ - e + e) * N = θ * ((1 - e) * N) by ring]
      exact h
    | weightCut ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ weightBelow p dep (PrimeFieldClosure p) (fun l => (ω l : ℝ)) (((1 - e) * γ + e - e) * N)
      rw [show ((1 - e) * γ + e - e) * N = γ * ((1 - e) * N) by ring]
      exact hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))

end RationalAbcReading.LocalEstimate
