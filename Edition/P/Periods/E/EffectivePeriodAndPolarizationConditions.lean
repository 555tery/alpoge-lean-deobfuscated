/- Reading edition
Formulates computable bounds for period comparisons, theta heights, trace duals,
equivariant polarizations, finite form representatives and good reduction finiteness.
-/

import P.Periods.A.AdelicGaloisPolarizationStatements
import P.Periods.I.IsogenyCorrespondenceStatements

namespace PeriodLatticeRealization

open Matrix AbelianVarietyGalois NumberField

def HoldsForBoundedFields (b n : ℕ) (P : ∀ {K : ComplexSubfield} {A : AbelianVariety3 K} {e g}, UniformizationData A e g → Prop) : Prop :=
  ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) (g : ℕ) (F : UniformizationData A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 A w) → P F

def IsPeriodLatticeCommensurable {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop := Transcendence.K.CellAssignment Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ periodLattice3 Ω) ∧ ∀ z ∈ periodLattice3 Ω, k • N *ᵥ z ∈ Λ

def EffectivePeriodComparison : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → IsSiegelLatticeEmbedding Λ W → IsComplexStructure (periodMatrix W) j →
  GeneratedBySmallTrace j (-J (Fin h) ℤ) t → IsPeriodLatticeCommensurable Λ Ω t.factorial → HasPolarizedPeriodMaps Ω W (H t).factorial

variable (β : ℕ → ℕ)

def EffectiveEightfoldThetaHeight : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, ForBoundedPeriodLattices (β n) n fun {g} Λ =>
  ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
    IsSiegelLatticeEmbedding Λ Ω ∧ HasBoundedThetaHeight (H n) Ω ∧ IsComplexStructure (periodMatrix Ω) j ∧ GeneratedBySmallTrace j (-J _ ℤ) (H n)

def EffectiveCoverThetaHeight : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, ForBoundedPeriodLattices (β n) n fun Λ =>
  ∀ Ω, IsPeriodLatticeCommensurable Λ Ω k.factorial → HasBoundedThetaHeight (H n k) Ω

def EffectiveTraceDualAndPolarization : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, HoldsForBoundedFields (β n) n fun F =>
  HasTraceDuality F.complex (H n).factorial ∧ ∃ E, IsPolarizationForm F.complex E (H n).factorial

def EffectiveEquivariantPolarization : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, HoldsForBoundedFields (β n) n fun F =>
  ∀ χ, IsCyclotomicCharacter χ → ∃ E, IsPolarizationForm F.complex E (H n).factorial ∧ ∀ s, ScalesPolarization (F.law s) (χ s) E E

def EffectivePolarizedRepresentatives : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ ∀ n k,
  ∃ S : ∀ g, Finset (Matrix (symplecticIndex g) (symplecticIndex g) ℝ × Matrix (symplecticIndex g) (symplecticIndex g) ℤ), (∀ g, (S g).card ≤ B n k) ∧
    HoldsForBoundedFields (β n) n fun {_ _ _ g} F => ∀ E, IsPolarizationForm F.complex E k.factorial →
      ∃ x ∈ S g, ∃ a, IsUnit a ∧ IntertwinesComplex F.complex x.1 a ∧ aᵀ * x.2 * a = E

def EffectiveGoodReductionFiniteness : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ β n, GoodReductionFinitenessBound g (min (β n) n) n (B n)

end PeriodLatticeRealization
