/- Reading edition
Defines periodic and small points of polynomial plane automorphisms and formulates
finiteness and classification statements involving reversing involutions and common
iterates.
-/

import Mathlib
set_option autoImplicit false

noncomputable section
namespace logHouseBound
open MvPolynomial Filter

abbrev Place2 (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev PolynomialRingAut (K : Type) [Field K] := Place2 K ≃ₐ[K] Place2 K
section
variable {K : Type} [Field K]
def act2 (f : PolynomialRingAut K) (x : Fin 2 → K) : Fin 2 → K := fun i => eval x (f (X i))
def indexWeight (f : PolynomialRingAut K) : ℕ := max (f (X 0)).totalDegree (f (X 1)).totalDegree
def HasUnboundedDegreeGrowth (f : PolynomialRingAut K) : Prop := ¬ ∃ c, ∀ n : ℕ, indexWeight (f ^ n) ≤ c
def periodicPoints (f : PolynomialRingAut K) : Set (Fin 2 → K) := Function.periodicPts (act2 f)
def EightfoldSymplecticData (P : Place2 K) : Set (Fin 2 → K) := {x | eval x P = 0}
def IsReversingFixedLocus (f : PolynomialRingAut K) (C : Set (Fin 2 → K)) : Prop :=
  ∃ (σ : PolynomialRingAut K) (l : ℕ), 0 < l ∧ σ * σ = 1 ∧ σ * f ^ l * σ = (f ^ l)⁻¹ ∧ Function.fixedPoints (act2 σ) = C
def HaveCommonNonzeroPower (f g : PolynomialRingAut K) : Prop := ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ f ^ m = g ^ n
def CoveredByCommonPeriodicCurves (f g : PolynomialRingAut K) (S : Set (Fin 2 → K)) : Prop :=
  ∃ T : Finset (Place2 K), (∀ P ∈ T, Irreducible P ∧ IsReversingFixedLocus f (EightfoldSymplecticData P) ∧
      IsReversingFixedLocus g (EightfoldSymplecticData P)) ∧ (S \ ⋃ P ∈ T, EightfoldSymplecticData P).Finite
end

def periodicPointsOnCurveStatement : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f :
    PolynomialRingAut K), HasUnboundedDegreeGrowth f →
  ∀ P : Place2 K, Irreducible P → ((periodicPoints f ∩ EightfoldSymplecticData P).Infinite ↔
      IsReversingFixedLocus f (EightfoldSymplecticData P))
def commonPeriodicPointsStatement : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g :
    PolynomialRingAut K), HasUnboundedDegreeGrowth f → HasUnboundedDegreeGrowth g →
  (¬ HaveCommonNonzeroPower f g ↔ CoveredByCommonPeriodicCurves f g (periodicPoints f ∩ periodicPoints g))

abbrev Qbar : Type := AlgebraicClosure ℚ
def sumAbsLogHeights (x : Fin 2 → Qbar) : ℝ := ∑ i, NumberField.absLogHeight₁ (x i)
def small (f : PolynomialRingAut Qbar) (ε : ℝ) : Set (Fin 2 → Qbar) :=
  {x | ∃ᶠ n : ℕ in atTop, sumAbsLogHeights (act2 (f ^ n) x) + sumAbsLogHeights (act2 (f ^ n)⁻¹ x) ≤ ε * indexWeight (f ^ n)}
def smallPointsOnCurveStatement : Prop := ∀ f : PolynomialRingAut Qbar, HasUnboundedDegreeGrowth f →
    ∀ P : Place2 Qbar, Irreducible P → ¬ IsReversingFixedLocus f (EightfoldSymplecticData P) →
  ∃ ε > 0, (small f ε ∩ EightfoldSymplecticData P).Finite
def commonSmallPointsStatement : Prop := ∀ f g : PolynomialRingAut Qbar, HasUnboundedDegreeGrowth f →
    HasUnboundedDegreeGrowth g → ¬ HaveCommonNonzeroPower f g → ∃ ε > 0, CoveredByCommonPeriodicCurves f g
    (small f ε ∩ small g ε)

end logHouseBound
