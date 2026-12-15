/- Reading edition
Defines models admitting quasi-finite lifts of multiplication maps, and states that a
degree bound for model multipliers holds exactly when it holds eventually over finite
extensions.
-/

module
public import P.AbelianHeights.C.ConductorDiscriminantHeightBounds
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open CategoryTheory AlgebraicGeometry MonObj NumberField Neron2 Dual

def IsSemistable2 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety2 L} (𝒩 : ImportedSmoothModel A R) :
    Prop := Surjective 𝒩.hom ∧ ∀ n : ℕ, 0 < n → ∃ f : 𝒩.left ⟶ 𝒩.left, LocallyQuasiFinite f ∧ f ≫ 𝒩.hom = 𝒩.hom ∧
      𝒩.generic2 ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.generic2

def ModelDegreeBoundCriterion : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
  (m : ImportedTopFormModel K A.functionField2 A.dim) (𝒩 : ImportedSmoothModel A (𝓞 K)), m.Regular2 →
  IsSemistable2 𝒩 ∨ IsProper 𝒩.hom → ∀ H, DegreeBelow2 m (𝒩.multiplierSet (m.formIn2 K A.functionField2)) H ↔
    Eventually2 K A.functionField2 fun L' K' _ _ _ _ _ => DegreeBelow2 m (smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K')) H

def IsHeightBound (C : ℕ → ℕ → ℕ → ℕ) : Prop := ConductorHeightBoundShape C fun K _ _ A m H =>
  ∀ 𝒩 : ImportedSmoothModel A (𝓞 K), IsSemistable2 𝒩 ∨ IsProper 𝒩.hom →
    DegreeBelow2 m (𝒩.multiplierSet (m.formIn2 K A.functionField2)) H

end ArithmeticCore.AbelianHeights2.Semistable2
