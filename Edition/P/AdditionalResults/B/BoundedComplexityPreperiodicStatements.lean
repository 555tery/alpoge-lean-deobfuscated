/- Reading edition
Defines bounded-complexity polynomials, varieties and self-maps via degree and algebraic
coefficient bounds, the points whose iterates become proportional within n steps, and the
computable uniform bound statements for one or two maps.
-/

import P.AdditionalResults.U.UniformBoundsForDynamicalPointLoci
import P.AdditionalResults.P.PlaneAutomorphismPeriodicAndSmallPoints
set_option autoImplicit false
noncomputable section
namespace Complexes
open MvPolynomial Coordinates4
section cmFieldPropertiesProof
variable {k : Type} [Field k] {ι : Type} {N d : ℕ}
def IsAlgebraicBounded (σ : ℕ) (a : k) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0
def isBoundedPoly (σ : ℕ) (A : MvPolynomial ι k) : Prop := A.totalDegree ≤ σ ∧ ∀ m, IsAlgebraicBounded σ (A.coeff m)
def IsBoundedProjectiveVariety (σ : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := ∃ W : Set (MvPolynomial (Fin (N + 1)) k),
  (∀ A ∈ W, isBoundedPoly σ A ∧ ∃ e, A.IsHomogeneous e) ∧ Y = {x | x ≠ 0 ∧ ∀ A ∈ W, eval x A = 0}
def isBoundedMap (σ : ℕ) (f : ProjectiveEndomorphism k N d) : Prop := N ≤ σ ∧ 2 ≤ d ∧ ∀ i, isBoundedPoly σ (f.F i)
def preperiodicUpTo (f : ProjectiveEndomorphism k N d) (n : ℕ) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∃ c : k, f.map_mem2^[b] x = c • f.map_mem2^[a] x}
end cmFieldPropertiesProof
def Quantitative2 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f : ProjectiveEndomorphism Qbar N d) (Y : Set (Fin (N + 1) → Qbar)), isBoundedMap σ f → IsBoundedProjectiveVariety σ Y →
    let Z := degreeClosure3 (G σ) (Y ∩ preperiodicUpTo f (T σ))
    IsBoundedProjectiveVariety (G σ) Z ∧ Z ⊆ Y ∧ IsDenseIn f.preperiodicPoints Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def EffectiveCommonSmallHull : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f g : ProjectiveEndomorphism Qbar N d) (Y : Set (Fin (N + 1) → Qbar)), isBoundedMap σ f → isBoundedMap σ g → IsBoundedProjectiveVariety σ Y →
    let Z := degreeClosure3 (G σ) (Y ∩ preperiodicUpTo f (T σ) ∩ preperiodicUpTo g (T σ))
    Z ⊆ Y ∧ IsDenseIn (f.preperiodicPoints ∩ g.preperiodicPoints) Z ∧ Y ∩ f.small (1 / (G σ + 1)) ∩ g.small (1 / (G σ + 1)) ⊆ Z
def EffectiveBoundedness : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ N d : ℕ) (f : ProjectiveEndomorphism ℂ N d), isBoundedMap σ f → f.Bounded2 σ (G σ)
def EffectiveReversorOrBoundedPeriod : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ : ℕ) (f : logHouseBound.PolynomialRingAut Qbar) (P : logHouseBound.Place2 Qbar), (∀ i, isBoundedPoly σ (f (X i))) → isBoundedPoly σ P →
  logHouseBound.HasUnboundedDegreeGrowth f → Irreducible P →
    (∃ (s : logHouseBound.PolynomialRingAut Qbar) (l : ℕ), 0 < l ∧ l ≤ G σ ∧ logHouseBound.indexWeight s ≤ G σ ∧ s * s = 1 ∧ s * f ^ l * s = (f ^ l)⁻¹ ∧
      Function.fixedPoints (logHouseBound.act2 s) = logHouseBound.EightfoldSymplecticData P) ∨
    ∀ x ∈ logHouseBound.small f (1 / (G σ + 1)) ∩ logHouseBound.EightfoldSymplecticData P, ∃ n, 0 < n ∧ n ≤ G σ ∧ (logHouseBound.act2 f)^[n] x = x
end Complexes
