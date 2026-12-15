/- Reading edition
Defines integral endomorphism rings commuting with a complex structure, principal
polarizations, Rosati traces, polarization finiteness and splitting conditions, and states
uniform bounds relating period lattices to Siegel lattices.
-/

import P.Periods.P.PeriodLatticeClassificationPredicates

namespace PeriodLatticeRealization

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

def endomorphismRing (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure IsPrincipalPolarization (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  detIsUnit : IsUnit E.det

noncomputable def rosatiTrace (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def FinitelyManyPolarizations (j : Matrix κ κ ℝ) (N : ℕ) : Prop := ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, IsPrincipalPolarization j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ endomorphismRing j, Uᵀ * F a * U = F b

def GeneratedBySmallTrace (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop := ∀ T ∈ endomorphismRing j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ endomorphismRing j ∧ rosatiTrace E S ≤ t}

def HasBoundedSplitting (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop := ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def SmallTraceGenerationBound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
  Fintype.card κ ≤ N → IsPrincipalPolarization j E → FinitelyManyPolarizations (blockDiagonal fun _ : Fin 4 => j) N → GeneratedBySmallTrace j E (H N)

def IdempotentSplittingBound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → IsPrincipalPolarization j E → GeneratedBySmallTrace j E t → ∀ e ∈ endomorphismRing j, e * e = e →
    HasBoundedSplitting j e (H t).factorial

abbrev periodMatrix (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ := fromCols Ω 1

def IsComplexStructure (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i => (x i : ℂ)

def IsogenousToSiegelLattice (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop := ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, Transcendence.K.CellAssignment Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ periodLattice3 Ω) ∧ ∀ z ∈ periodLattice3 Ω, k • N *ᵥ z ∈ Λ

open AbelianVarietyGalois NumberField in
def HoldsForBoundedPeriodLattices (n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ CoordinateFamily A σ),
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n → (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 A w) →
    IsNormalizedExponential (U := U) t u → P u.ker

def IsSiegelLatticeEmbedding {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop := Transcendence.K.CellAssignment Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ periodLattice3 Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ periodLattice3 Ω

def UniformPolarizationFiniteness : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, HoldsForBoundedPeriodLattices n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, IsSiegelLatticeEmbedding Λ Ω ∧
    ∀ j, IsComplexStructure (periodMatrix Ω) j → FinitelyManyPolarizations (blockDiagonal fun _ : Fin 4 => j) (H n)

def UniformIsogenyIndexBound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, HoldsForBoundedPeriodLattices n (IsogenousToSiegelLattice · (H n).factorial)

def FinitelyManyPeriodLattices : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ HoldsForBoundedPeriodLattices n fun {g} Λ => ∃ Λ' ∈ S g, ComplexLinearlyEquivalent Λ Λ'

end PeriodLatticeRealization
