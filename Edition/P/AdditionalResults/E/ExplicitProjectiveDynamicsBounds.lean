/- Reading edition
Defines explicit degree bounds for vanishing polynomials, canonical height lower bounds
and cardinality estimates for distinguished sets of projective points over number fields.
-/

import P.AdditionalResults.P.PlaneDynamicsCountingConjectures
import P.AdditionalResults.P.ProjectiveEndomorphismStatements
set_option autoImplicit false

namespace SupplementaryConsequences
open MvPolynomial

def slotDegree : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ slotDegree k x
def const (n : ℕ) : ℕ := slotDegree (slotDegree 99 n) 1
def doubleExpBound2 (N : ℕ) : ℕ := 2 ^ 2 ^ (21 * N + 200)

def SmallPointCountBound : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ doubleExpBound2 N ∧
    ∀ x, x ≠ 0 → (const (N + δ) * Module.finrank ℚ K ^ doubleExpBound2 N : ℕ) * f.canon2 x ≤ 1 → eval x G = 0
def UniformPreperiodicHypersurface : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ doubleExpBound2 N ∧ ∀ x, x ≠ 0 → f.FrameReduction x → eval x G = 0
def LowerHeightBound : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.FrameReduction x → 1 ≤ (δ : ℝ) ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250) * f.canon2 x
def ApproxPrimeShiftPointCountBound : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.ApproxPrimeShift P.rep) →
    T.card ≤ const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250
def Uniform3 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.FrameReduction P.rep) →
    T.card ≤ δ ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250)
def PreperiodicPoints : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.FrameReduction P.rep) →
    T.card ≤ slotDegree (slotDegree (250 * δ) 1) 1 * Module.finrank ℚ K ^ slotDegree (250 * δ) 1

end SupplementaryConsequences
