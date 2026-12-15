/- Reading edition
Defines statements about multivariate polynomials with degree control, namely eliminating
variables via substitutions δX − h, pseudodivision by a leading-coefficient polynomial,
and vanishing of reduced remainders, combined into a main implication.
-/

module
public import P.AbelianHeights.S.SeparatingReductionEffectiveBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

def substitutionEliminationBound : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (R : Type) [CommRing R] (X' : Finset ι) (δ : MvPolynomial ι R)
    (h : ι → MvPolynomial ι R) (s : ℕ), (∀ v ∈ δ.vars, v ∉ X') →
    (∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') → δ.totalDegree ≤ s →
    (∀ x ∈ X', (h x).totalDegree ≤ s) → ∀ q : MvPolynomial ι R,
      ∃ (q₁ : MvPolynomial ι R) (e : ι → MvPolynomial ι R), (∀ v ∈ q₁.vars, v ∉ X') ∧
        q₁.totalDegree ≤ q.totalDegree * (s + 1) ∧
        (∀ x, (e x).totalDegree ≤ (q.totalDegree + 1) * (s + 1)) ∧
        δ ^ q.totalDegree * q - q₁ = ∑ x ∈ X', e x * (δ * X x - h x)

def pseudoDivisionBound2 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (R : Type) [CommRing R] (y : ι) (a R₀ : MvPolynomial ι R)
    (d s : ℕ), R₀.degreeOf y < d → (∀ v ∈ a.vars, v ≠ y) → a.totalDegree ≤ s →
    (a * X y ^ d + R₀).totalDegree ≤ s → ∀ q : MvPolynomial ι R, ∃ Q r : MvPolynomial ι R,
      a ^ (q.totalDegree + 1) * q = Q * (a * X y ^ d + R₀) + r ∧ r.degreeOf y < d ∧
      Q.totalDegree ≤ (q.totalDegree + 1) * (s + 1) ∧
      r.totalDegree ≤ (q.totalDegree + 1) * (s + 1) ∧
      (∀ v ∈ Q.vars, v ∈ q.vars ∨ v ∈ (a * X y ^ d + R₀).vars) ∧
      (∀ v ∈ r.vars, v ∈ q.vars ∨ v ∈ (a * X y ^ d + R₀).vars)

def reducedRemainderVanishes : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (V : JacobianPresentation ι) (P : V.SeparatingReductionData) (K : Type) [Field K]
    (r : MvPolynomial ι K), (∀ v ∈ r.vars, v ∉ V.dependent ∨ v = P.expTower) →
    r.degreeOf P.expTower < P.degree → map (Int.castRingHom K) V.Δ ≠ 0 →
    (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
      aeval x r = 0) → r = 0

def eliminationInputsImplyMain : Prop :=
  substitutionEliminationBound → pseudoDivisionBound2 → reducedRemainderVanishes →
    ordinaryVanishingBounds ordinaryDeltaExponentBound ordinaryMultiplierDegreeBound

end ArithmeticCore.AbelianHeights2
