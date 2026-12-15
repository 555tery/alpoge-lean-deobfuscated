/- Reading edition
Defines complex linear equivalence of lattices, projective embeddings of compact quotients
and a computable counting criterion for periods satisfying arithmetic bounds.
-/

import P.Periods.P.PeriodRealizationHeightBoundPredicates
import P.Periods.S.SmallHeightThetaRelations

namespace PeriodLatticeRealization

open Transcendence.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def periodLattice3 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  ((fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft _)).range

def ComplexLinearlyEquivalent (Λ Λ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, T v ∈ Λ' ↔ v ∈ Λ

structure IsProjectiveLatticeEmbedding (f : (Fin g → ℂ) → ι → ℂ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : ∀ z, f z ≠ 0
  hNondegenerate16 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  fibre : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, z - w ∈ Λ

def twiceFactorialPeriodBound (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * projectionBoundConstant g 2).factorial

def IsArithmeticallyBoundedPeriodLattice (n : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop := open AbelianVarietyGalois NumberField in
  ∃ (K : ComplexSubfield) (_ : NumberField K) (A : AbelianVariety3 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ CoordinateFamily A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ) (h : dim A = g), (Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) ∧
    (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 A w) ∧ IsNormalizedExponential (U := U) t u ∧ CellAssignment Ω ∧ N.det ≠ 0 ∧
    (∀ z, u (N *ᵥ z) = 0 → z ∈ periodLattice3 Ω) ∧ (∀ z ∈ periodLattice3 Ω, n.factorial • u (N *ᵥ z) = 0) ∧ Λ = h ▸ u.ker

def HasComputableLatticeCount : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
  S.card ≤ B n ∧ ∀ Λ, IsArithmeticallyBoundedPeriodLattice n Λ → ∃ Λ' ∈ S, ComplexLinearlyEquivalent Λ Λ'

end PeriodLatticeRealization
