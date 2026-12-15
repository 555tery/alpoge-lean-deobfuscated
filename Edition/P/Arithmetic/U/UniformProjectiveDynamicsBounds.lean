/- Reading edition
Defines uniform bounds for finite forward invariant sets, preperiodic points and torsion,
together with reductions using homogeneous generation and number field degree.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

noncomputable section
namespace ArithmeticCore.UltraproductHeights
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)
def MapsToProjectivePoint (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x y : Projectivization F (Fin (M + 1) → F)) : Prop :=
  ∃ c : F, c ≠ 0 ∧ lift f x.rep = c • y.rep
def HasHomogeneousCoordinatePowerIdentities (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (q β : ℕ)
    (P : Set (Projectivization F (Fin (M + 1) → F))) : Prop :=
  ∃ A : Fin (M + 1) → Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ j l, (A j l).IsHomogeneous (β - q)) ∧
    ∀ x ∈ P, ∀ j, x.rep j ^ β = ∑ l, eval x.rep (A j l * f l)
def IsProjectivelyPreperiodic (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Projectivization F (Fin (M + 1) → F)) :
    Prop := ∃ (i j : ℕ) (c : F), i < j ∧ (lift f)^[j] x.rep = c • (lift f)^[i] x.rep

def InvariantSetBoundAtDegree (d : ℕ) : Prop := ∀ M q β : ℕ, 2 ≤ q → q ≤ β → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      ∀ P : Set (Projectivization F (Fin (M + 1) → F)), P.Finite → (∀ x ∈ P, ∃ y ∈ P, MapsToProjectivePoint f x y) →
        HasHomogeneousCoordinatePowerIdentities f q β P → P.ncard ≤ B

def UniformInvariantSetBound : Prop := ∀ d, InvariantSetBoundAtDegree d

def UniformPreperiodicPointBound : Prop := ∀ N q d : ℕ, 2 ≤ q → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) →
        {x | IsProjectivelyPreperiodic f x}.encard ≤ B

def UniformTorsionBoundForProjectiveModels : Prop := ∀ M q β d : ℕ, 2 ≤ q → q ≤ β → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      ∀ (G : Type) [AddCommGroup G] (ι : G → Projectivization F (Fin (M + 1) → F)) (n : ℤ), Function.Injective ι →
        (∀ g, MapsToProjectivePoint f (ι g) (ι (n • g))) → HasHomogeneousCoordinatePowerIdentities f q β (Set.range ι) →
            {g : G | IsOfFinAddOrder g}.encard ≤ B

def UniformCoordinatePowerGeneration : Prop := ∀ N q : ℕ, 1 ≤ q → ∃ β, q ≤ β ∧ ∀ (F : Type) [Field F] [CharZero F]
  (f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F), (∀ l, (f l).IsHomogeneous q) →
    (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) → HasHomogeneousCoordinatePowerIdentities f q β Set.univ
def InvariantSetDegreeReduction : Prop := InvariantSetBoundAtDegree 1 → UniformInvariantSetBound
def PreperiodicPointBoundReduction : Prop := UniformCoordinatePowerGeneration → UniformInvariantSetBound → UniformPreperiodicPointBound
def TorsionBoundReduction2 : Prop := UniformInvariantSetBound → UniformTorsionBoundForProjectiveModels

end ArithmeticCore.UltraproductHeights
