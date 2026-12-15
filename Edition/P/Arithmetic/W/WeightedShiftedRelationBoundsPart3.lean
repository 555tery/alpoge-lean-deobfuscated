/- Reading edition
Establishes monotonicity and join and meet inequalities for weighted shifted relations,
then bounds cumulative discrepancies for pairwise coprime moduli by the join defect away
from a prime.
-/

import P.Arithmetic.L.LocalArithmeticEstimateStatements
import P.Arithmetic.W.WeightedRelationBasicProofs
import P.Auxiliary.S.ShiftedUnitJoinsAndRelationRecovery
import P.Auxiliary.P.PrimeLocalShiftedRelationBounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone ValuedLattice
open AuxiliaryTheory.EffectiveMixedShimuraModelForm.FinitePlace2 (supportFunction)

theorem local_shifted_rel_mono {A : ArithmeticModel} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : LocalRelations.localShiftedRel ℓ φ U U' ≤ LocalRelations.localShiftedRel ℓ φ' U U' :=
  ENNReal.toReal_mono (LocalRelations.rel_shifted_unit_ne_top (A.pure2 ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.rel_anti_right _ (ClosedSubmoduleTheory.joinShiftedUnit_antitone h _))

theorem not_mem_prime_support_of_not_dvd2 {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ supportFunction m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

theorem sum_join_defects_le_valuation_defect {A : ArithmeticModel} (d : DegreeTheory A) (q : Nat.Primes) {U U' : A.M.Sub Unit}
    (hU : A.Generated U)
    (hU' : A.Generated U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.localJoinDefect ℓ U U' ≤ joinDefectAwayFrom A q U U' := by
  have h : Real.log q * A.localJoinDefect q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.localJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U' := by
    have h' := (LocalRelations.summable_log_mul_join_defect d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold joinDefectAwayFrom Preliminaries.globalJoinDefect
  linarith

theorem log_mul_rel_sub_weighted_shifted_rel_le {A : ArithmeticModel} (d : DegreeTheory A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit}
    (hU : A.Generated U) (hU' : A.Generated U') :
    Real.log m * φ * rel U U' - Preliminaries.weightedShiftedRelation A m φ U U' ≤ ∑ ℓ ∈ supportFunction m,
        Real.log ℓ * A.localJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', Preliminaries.WeightedRelationEstimates.log_mul_mul_eq_sum_factorization2]
  simp only [Preliminaries.weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact Preliminaries.WeightedRelationEstimates.factor_log_sum_le fun ℓ =>
    LocalRelations.mul_rel_le_localShiftedRel_add_defect ℓ d (Preliminaries.WeightedRelationEstimates.mul_factorization_nonneg hφ ℓ) hU hU'

theorem weighted_shifted_relation_bounds : relationAxioms := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold Preliminaries.weightedShiftedRelation
    exact Preliminaries.WeightedRelationEstimates.factor_log_sum_le fun ℓ => local_shifted_rel_mono ℓ (Preliminaries.WeightedRelationEstimates.mul_factorization_nonneg hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := sum_join_defects_le_valuation_defect d q hU hU' (not_mem_prime_support_of_not_dvd2 hq)
    have hsup : Preliminaries.weightedShiftedRelation A m φ (U ⊔ U') V ≤
        Preliminaries.weightedShiftedRelation A m φ U V + Preliminaries.weightedShiftedRelation A m φ U' V + ∑ ℓ ∈ supportFunction m,
            Real.log ℓ * A.localJoinDefect ℓ U U' := by
      simp only [Preliminaries.weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
      exact Preliminaries.WeightedRelationEstimates.factor_log_sum_le fun ℓ =>
        LocalRelations.localShiftedRel_sup_le ℓ d (Preliminaries.WeightedRelationEstimates.mul_factorization_nonneg hφ ℓ) hU hU' V
    have hinf : Preliminaries.weightedShiftedRelation A m φ V (U ⊓ U') ≤
        Preliminaries.weightedShiftedRelation A m φ V U + Preliminaries.weightedShiftedRelation A m φ V U' + ∑ ℓ ∈ supportFunction m,
            Real.log ℓ * A.localJoinDefect ℓ U U' := by
      simp only [Preliminaries.weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
      exact Preliminaries.WeightedRelationEstimates.factor_log_sum_le fun ℓ =>
        LocalRelations.localShiftedRel_inf_right_le ℓ d (Preliminaries.WeightedRelationEstimates.mul_factorization_nonneg hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have hPairwiseDisjoint : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => supportFunction (m f) :=
        fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ hMemRight => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hMemRight)
    have hq' : q ∉ Finset.univ.biUnion fun f => supportFunction (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => not_mem_prime_support_of_not_dvd2 (hq f)
    refine (Finset.sum_le_sum fun f _ => log_mul_rel_sub_weighted_shifted_rel_le d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion hPairwiseDisjoint]
    exact sum_join_defects_le_valuation_defect d q hU hU' hq'

end ArithmeticCore.E.IsAdmissibleZeta
