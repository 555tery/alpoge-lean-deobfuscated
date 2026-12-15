/- Reading edition
Sums local inequalities with logarithmic prime weights to prove nonnegativity, an explicit
upper bound and the triangle inequality for weighted shifted relations.
-/

module

public import P.Arithmetic.F.FiltrationStepAndDistanceEstimates
import P.Auxiliary.P.PrimeLocalShiftedRelationBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticCore.E.Preliminaries
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice
open AuxiliaryTheory.EffectiveMixedShimuraModelForm.FinitePlace2 (supportFunction)

private theorem log_mul_mul_eq_sum_factorization (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ supportFunction m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem sum_log_prime_mul_mono {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem mul_factorization_nonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem weightedShiftedRelation_bounds : hKPow := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold weightedShiftedRelation
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [log_mul_mul_eq_sum_factorization]
    unfold weightedShiftedRelation
    exact sum_log_prime_mul_mono fun ℓ => LocalRelations.localShiftedRel_le_mul_rel ℓ (mul_factorization_nonneg hφ ℓ) U U'

theorem weightedShiftedRelation_triangle : WeightedShiftedRelationTriangle := by
  intro A m φ U U' hUSpec hφ
  simp only [weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_prime_mul_mono fun ℓ => LocalRelations.localShiftedRel_triangle ℓ (mul_factorization_nonneg hφ ℓ) U U' hUSpec

end ArithmeticCore.E.Preliminaries
