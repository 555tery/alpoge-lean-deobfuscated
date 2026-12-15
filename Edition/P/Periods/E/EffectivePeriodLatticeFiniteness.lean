/- Reading edition
Defines uniform conditions on normalized exponential kernels under arithmetic bounds,
including computable integer data and bounded finite families of lattice representatives.
-/

import P.Periods.C.ComputablePeriodLatticePresentations

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField in
def ForBoundedPeriodLattices (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ CoordinateFamily A σ),
    Module.finrank ℚ K ≤ b → dim A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 A w) → IsNormalizedExponential (U := U) t u → P u.ker

def EffectivePeriodLatticeData : Prop := ∀ b, ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, ForBoundedPeriodLattices b n (BoundedPeriodPresentation (H n) (R n))

def EffectivePeriodLatticeFiniteness : Prop := ∀ b, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ ForBoundedPeriodLattices b n fun {g} Λ => ∃ Λ' ∈ S g, ComplexLinearlyEquivalent Λ Λ'

end PeriodLatticeRealization
