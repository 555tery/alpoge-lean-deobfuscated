/- Reading edition
Establishes the discretization, box defect, adjusted section degree, section defect and
good reduction bounds for a degree theory, each with an explicit numerical constant.
-/

import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums
import P.Auxiliary.G.GaussianTailEntropyEstimates
import P.Auxiliary.L.LogarithmicPrimeFactorization
import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
import P.Auxiliary.R.ReductionDefectOfSupportFiltrations
import P.Auxiliary.M.MeasuredSublatticeVolumeAndShifts

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithBounds.Abc.ExplicitConstants
open AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
open AuxiliaryTheory.DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F} {δ R : ℝ}
theorem _root_.ArithBounds.Abc.ExplicitConstants.discretization_bound_holds {C : ℝ} (hC : (3 + 4 *
    √gaussianFourthMoment) * Real.pi ≤ C) :
    d.DiscretizationBound C := by
  intro x δ θ hδ a hx
  have fin : A.isFiniteBasic (((A.F x).discretize δ θ hδ).truncate2 a) := by
    refine ⟨Filtration2.discretize_truncate_finite_range _ θ hδ a, fun b => ?_⟩
    rw [Filtration2.step_truncate]
    split_ifs
    exacts [generated_top, generated_of_mem ⟨x, _, hx, rfl⟩, generated_bot]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.norm_nonneg2 hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate2 a).step b) ≤
      (3 + 4 * √gaussianFourthMoment) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [Filtration2.step_truncate]
    split_ifs
    · rw [d.deg_top, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toEquivariantModel.val_step_embed hx]
      refine binEntropy_gaussianTail_le_profile x.norm_nonneg2 hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.deg_bot, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_deg_step fin).neg
      ((integrable_inv_one_add_div_sq hs).const_mul _) bound
  rw [integral_const_mul, integral_inv_one_add_div_sq hs] at le
  rw [D, ← integral_neg, (A.toEquivariantModel.degree_norm_embed hx).2]
  exact le.trans (by nlinarith)
theorem _root_.ArithBounds.Abc.ExplicitConstants.box_defect_bound_holds {C : ℝ} (hC : 96 ≤
    C) : d.BoxDefectLowerBound C := by
  intro y z δ R hδ hR hyBound hzBound hy hz
  have h := d.integral_add_le_merge hδ hR hyBound hzBound hy hz d.deg d.deg_bot d.deg_top (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.sup_left hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [boxDegreeDefect, D]
  linarith

end DegreeTheory
namespace DegreeTheory
open AuxiliaryTheory.DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A)

private theorem mul_sq_log_mono {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem _root_.ArithBounds.Abc.ExplicitConstants.adjusted_section_bound_holds {C : ℝ} (hC : 90 ≤
    C) : d.AdjustedSectionDegreeBound C := by
  intro k E ν e he
  linarith [SupportReduction.adjustedDegree_sections_large_degree E d ν he, mul_sq_log_mono hC E.H e]

private theorem sum_prime_terms_le_degree_add_error {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : IntegralSupportData A k)
    (hR : 1 ≤ E.degree2) {e : ℕ}
    (he : e ≤ 2 * E.degree2 + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (SupportReduction.jointJetMatrix E e) (SupportReduction.jointJetDomain E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by
  have law := SupportReduction.degree_sections_lower_with_defects E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (generated_sections_of_finite_basic E.toData2 E.fin e), mul_sq_log_mono hC E.H E.degree2]

theorem _root_.ArithBounds.Abc.ExplicitConstants.section_defect_bound_holds {C : ℝ} (hC : 90 ≤
    C) : d.SectionDegreeAndDefectBound C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.localDefect P (SupportReduction.jointJetMatrix E e) (SupportReduction.jointJetDomain E e),
      fun _ => ENNReal.toReal_nonneg,
    (sum_prime_terms_le_degree_add_error d) hC E hR he, fun P E' h => SupportReduction.dim_sections_jump_le_localDefect E d h e⟩
  have law := SupportReduction.degree_sections_lower_with_defects E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [mul_sq_log_mono hC E.H E.degree2]

theorem _root_.ArithBounds.Abc.ExplicitConstants.good_reduction_bound_holds {C : ℝ} (hC : 90 ≤ C) :
    d.GoodReductionBound C := by
  intro k E
  refine ⟨SupportReduction.reductionDefect E, SupportReduction.reductionDefect_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => SupportReduction.norm_sq_eval_reduction E h hp hp',
        fun p hp => SupportReduction.dist_sq_reduce_eval_le E h hp⟩⟩
  have hLogWeightedSumLe := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (SupportReduction.reductionDefect_le_sum_localDefect E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at hLogWeightedSumLe
  rw [Finset.sum_comm] at hLogWeightedSumLe
  refine hLogWeightedSumLe.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      (sum_prime_terms_le_degree_add_error d) hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end DegreeTheory
end ArithBounds.Abc.ExplicitConstants
