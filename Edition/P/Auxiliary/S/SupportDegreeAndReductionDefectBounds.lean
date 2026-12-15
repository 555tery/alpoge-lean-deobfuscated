/- Reading edition
Establishes finiteness and reduction properties of support data and combines local defect
estimates to obtain eventual degree and good reduction bounds.
-/

module

public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.R.ReductionDefectOfSupportFiltrations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable {A : ArithmeticModel} {k : ℕ}
theorem generated_sections_of_finite_basic (E : LocalModels.Data2 A.M k) (h : ∀ v, A.isFiniteBasic (E.z v)) (e :
    ℕ) : A.Generated (E.product_le_sections e) :=
  (E.word_saturatedFamily_and_sections (fun v => (h v).2) e e).2
theorem finite_basic_h_fiber_of_ne_zero (E : LocalModels.Data2 A.M k) (h : ∀ v, A.isFiniteBasic (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.isFiniteBasic ((E.h A.mass).eval2 p) := by
  refine ⟨(E.generated_steps_finite_range.image (·.eval2 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [E.supportFiltration_eval_step, E.eval_generatedFamily_eq_diagonal _ hp]
  exact generated_map _ (E.word_saturatedFamily_and_sections (fun v => (h v).2) _ _).1
theorem finite_basic_data_fiber (E : LocalModels.Data2 A.M k) (h : ∀ v, A.isFiniteBasic (E.z v)) (p : ℚ × ℚ) :
    A.isFiniteBasic (E.eval2 p) := by
  by_cases hp : E.IsAdapted p
  · exact E.supportFiltration_eval_of_adapted hp ▸ finite_basic_h_fiber_of_ne_zero E h hp.1
  · rw [LocalModels.Data2.eval2, dite_eq_right hp]
    exact isFiniteBasic.topPath
theorem IntegralSupportData.exists_reduction_of_distinct_rows_mod (E : IntegralSupportData A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.mappedLift v 0 0 * E.mappedLift w 0 1 - E.mappedLift v 0 1 * E.mappedLift w 0 0) :
    ∃ E', E.IsReduction P E' := by
  refine ⟨⟨fun v => intMatrixCast _ (E.mappedLift v), fun v => ?_, fun v w hvw e => h hvw ?_, fun v => A.restrictValue P (E.z v), E.R,
    fun v => bounded_by_reduce P (E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [← Int.cast_det, E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (algClosureZMod P)]
    push_cast
    exact sub_eq_zero.2 e
theorem red_sections_le (E : IntegralSupportData A k) (P : Nat.Primes) (E' : LocalModels.Data2 (A.res P).M k)
    (h : E.IsReduction P E') (e : ℕ) :
    A.red P (E.product_le_sections e) ≤ E'.product_le_sections e := SupportReduction.red_sections_le E h e
end ArithmeticModel

namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) (C : ℝ)

def AdjustedSectionDegreeBound : Prop := ∀ {k} (E : IntegralSupportData A k) (ν : LocalPointData A) (e : ℕ), 2 * E.degree2 ≤ e →
  ∑ v, -d.adjustedD ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.adjustedDegree2 ν (E.product_le_sections e)
def SectionDegreeAndDefectBound : Prop := ∀ {k} (E : IntegralSupportData A k) (e : ℕ), e ≤ 2 * E.degree2 + 1 → 1 ≤ E.degree2 →
  ∑ v, -d.D (E.z v) - C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) ≤ d.deg (E.product_le_sections e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) ∧
    ∀ P (E' : LocalModels.Data2 (A.res P).M k), E.IsReduction P E' → FiniteRankModel.size2 (E'.product_le_sections e) -
        FiniteRankModel.size2 (E.product_le_sections e) ≤ δ P

private theorem quadratic_log_cost_mono {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem eventually_adjusted_section_bound : ∀ᶠ C in atTop, d.AdjustedSectionDegreeBound C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [SupportReduction.adjustedDegree_sections_large_degree E d ν he, quadratic_log_cost_mono hC E.H e]

private theorem weighted_section_defect_sum_le {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : IntegralSupportData A k) (hR : 1 ≤ E.degree2) {e : ℕ}
    (he : e ≤ 2 * E.degree2 + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (SupportReduction.jointJetMatrix E e) (SupportReduction.jointJetDomain E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by
  have law := SupportReduction.degree_sections_lower_with_defects E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (generated_sections_of_finite_basic E.toData2 E.fin e), quadratic_log_cost_mono hC E.H E.degree2]

theorem eventually_section_degree_defect_bound : ∀ᶠ C in atTop, d.SectionDegreeAndDefectBound C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.localDefect P (SupportReduction.jointJetMatrix E e) (SupportReduction.jointJetDomain E e),
      fun _ => ENNReal.toReal_nonneg,
    d.weighted_section_defect_sum_le hC E hR he, fun P E' h => SupportReduction.dim_sections_jump_le_localDefect E d h e⟩
  have law := SupportReduction.degree_sections_lower_with_defects E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [quadratic_log_cost_mono hC E.H E.degree2]

theorem eventually_good_reduction_bound : ∀ᶠ C in atTop, d.GoodReductionBound C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨SupportReduction.reductionDefect E, SupportReduction.reductionDefect_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => SupportReduction.norm_sq_eval_reduction E h hp hp', fun p hp => SupportReduction.dist_sq_reduce_eval_le E h hp⟩⟩
  have hLogWeightedSumLe := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (SupportReduction.reductionDefect_le_sum_localDefect E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at hLogWeightedSumLe
  rw [Finset.sum_comm] at hLogWeightedSumLe
  refine hLogWeightedSumLe.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.weighted_section_defect_sum_le hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end DegreeTheory
end AuxiliaryTheory
