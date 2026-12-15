/- Reading edition
Sums bounds on individual filtration steps to control the support fiber degree at a
coprime pair and the logarithmically weighted error of reduction at finite primes.
-/

module

public import P.Auxiliary.P.ProjectiveEvaluationHeightBounds
import P.Auxiliary.I.IntegralJetMatricesAndFiltrationDegrees
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums
import P.Auxiliary.F.FiltrationApproximationAndMerging

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace PrimeDefects2
open MetricCone ArithmeticModel LocalModels
variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}

theorem fiber_D_eq_sum_neg_step_degree (hp : IsCoprime p.1 p.2) :
    d.D (E.supportFiltration.eval2 (intPairToRat p)) = ∑ j ∈ Finset.range (2 * E.degree2),
        -d.deg ((E.supportFiltration.eval2 (intPairToRat p)).step (E.degree2 - j)) := by
  have ne := cast_coprime_pair_ne_zero ℚ hp
  have sum := d.adjustedD_eq_neg_sum (LocalPointData.triv A) (finite_basic_h_fiber_of_ne_zero E.toData2 E.fin ne)
      (E.supportFiltration_eval_boundedBy ne)
  simp only [d.adjustedD_triv, d.adjustedDegree_triv] at sum
  rw [Finset.sum_neg_distrib, ← SupportReduction.sum_Ioc_eq_sum_fin _ fun a =>
      d.deg ((E.supportFiltration.eval2 (intPairToRat p)).step a)]
  exact sum

theorem reduction_dist_sq_le_step_error_sum (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : IntegralChangeOfBasis E P) :
    dist (A.restrictValue P (E.supportFiltration.eval2 (intPairToRat p))) (E'.1.supportFiltration.eval2 (p.1,
        p.2)) ^ 2 ≤ 4 * E.degree2 * ∑ j ∈ Finset.range (2 * E.degree2),
      ValuedLattice.dist2 (A.red P ((E.supportFiltration.eval2 (intPairToRat p)).step (E.degree2 - j)))
          ((E'.1.supportFiltration.eval2 (p.1, p.2)).step (E.degree2 - j)) := by
  have ne : intPairToRat p ≠ 0 := cast_coprime_pair_ne_zero ℚ hp
  have ne' := cast_coprime_pair_ne_zero (algClosureZMod P) hp
  have hx : GridBounded (A.restrictValue P (E.supportFiltration.eval2 (intPairToRat p))) 1 E.degree2 :=
      gridBounded_reduceFiltration P (grid_bounded_one_iff_integer_step.2 (E.supportFiltration_eval_boundedBy ne))
  have hy : GridBounded (E'.1.supportFiltration.eval2 (p.1, p.2)) 1 E.degree2 :=
      grid_bounded_one_iff_integer_step.2 (reduction_radius_eq E E' ▸ E'.1.supportFiltration_eval_boundedBy ne')
  have mean : (A.restrictValue P (E.supportFiltration.eval2 (intPairToRat p))).mean2 = (E'.1.supportFiltration.eval2 (p.1,
      p.2)).mean2 := by
    simp only [E.supportFiltration_degree_eq_sum ne, E'.1.supportFiltration_degree_eq_sum ne', E'.2.2.1, degree_reduce]
  have law := (Filtration2.dist_sq_and_norm_sq_sub_le hx.bounded2 hy.bounded2).1
  rw [Filtration2.integral_abs_sub_of_degree_eq mean, integral_eq_sum_ceil_grid one_pos (r := E.degree2) (fun a => by rw [← hx.1, ← hy.1])
    (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hy.bounded2.low a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact le_top))
    (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hx.2.2 a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact bot_le))] at law
  simp only [one_mul, mul_one] at law
  rw [SupportReduction.sum_Ioc_eq_sum_fin _ fun a =>
    ValuedLattice.rel ((A.restrictValue P (E.supportFiltration.eval2 (intPairToRat p))).step a)
        ((E'.1.supportFiltration.eval2 (p.1, p.2)).step a)] at law
  refine (law.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
  exact ValuedLattice.rel_le_dist4 _ _

theorem projective_bound_le_discr_factor {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.degree2 * importedProjectiveLevelBound d E C₀ p) ≤ d.nodeErrorBound C E p := by
  have hD : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.D_nonneg (E.fin v)
  have hh := ht_nonneg p
  have hL : 0 ≤ Real.log (2 * E.H * (E.degree2 + 1)) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (E.degree2 + 1))
  rw [DegreeTheory.nodeErrorBound, importedProjectiveLevelBound, base_proof]
  rcases Nat.eq_zero_or_pos E.degree2 with hR | hR
  · have : 0 ≤ C := by linarith
    simp only [hR, Nat.cast_zero, mul_zero, zero_mul] at hL ⊢
    positivity
  have hH : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 (SupportReduction.one_le_height_of_totalRadius_pos E hR)
  have hR' : (1 : ℝ) ≤ E.degree2 := Nat.one_le_cast.2 hR
  have log : Real.log (2 * E.H * E.degree2) ≤ Real.log (2 * E.H * (E.degree2 + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hLogNonneg : 0 ≤ Real.log (2 * E.H * E.degree2) := Real.log_nonneg (by nlinarith)
  generalize ∑ v, d.D (E.z v) = D, Real.log (2 * E.H * E.degree2) = L₀, Real.log (2 * E.H * (E.degree2 + 1)) = L,
    ht p = h at *
  generalize (E.degree2 : ℝ) = R at *
  calc 2 * (2 * R * ((2 * R + 1) * (2 * (D + C₀ * R ^ 2 * L₀)) + (104 * (R + 1) ^ 2 * L + 2 * (R + 1) * h)))
      ≤ 2 * (2 * (R + 1) * ((2 * (R + 1)) * (2 * (D + C₀ * (R + 1) ^ 2 * L)) +
        (104 * ((R + 1) * (R + 1) ^ 2) * L + 2 * ((R + 1) * (R + 1) ^ 2) * h))) := by
        gcongr <;> nlinarith
    _ = (R + 1) ^ 2 * (16 * D + (R + 1) ^ 2 * ((16 * C₀ + 416) * L + 8 * h)) := by ring
    _ ≤ (R + 1) ^ 2 * (C * D + (R + 1) ^ 2 * (C * L + C * h)) := by gcongr <;> linarith
    _ = _ := by ring

theorem fiber_degree_and_reduction_error_bound {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (indicatorWeight :
    d.SectionDegreeAndDefectBound C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.supportFiltration.eval2 (intPairToRat p)) ≤ d.nodeErrorBound C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.nodeErrorBound C E p) ∧
      ∀ P (E' : Data2 (A.res P).M k), E.IsReduction P E' →
        dist (A.restrictValue P (E.supportFiltration.eval2 (intPairToRat p))) (E'.supportFiltration.eval2 (p.1,
            p.2)) ^ 2 ≤ 4 * E.degree2 * err P := by
  choose! ε hPointwiseEstimate4 using fun j (hj : j ∈ Finset.range (2 * E.degree2)) =>
      exists_eval_step_reduction_bound d E indicatorWeight hp (Finset.mem_range.1 hj)
  have total : ∀ {f : ℕ → ℝ}, (∀ j ∈ Finset.range (2 * E.degree2), f j ≤ importedProjectiveLevelBound d E C₀ p) →
      2 * ∑ j ∈ Finset.range (2 * E.degree2), f j ≤ d.nodeErrorBound C E p := fun {f} hf => by
    have sum := Finset.sum_le_card_nsmul _ _ _ hf
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at sum
    linarith [projective_bound_le_discr_factor d E h₀ hC p]
  refine ⟨?_, fun P => 2 * ∑ j ∈ Finset.range (2 * E.degree2), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (hPointwiseEstimate4 j hj).nonneg P), fun s => ?_,
    fun P E' h => (reduction_dist_sq_le_step_error_sum E hp ⟨E', h⟩).trans ?_⟩
  · have hTotal := total fun j hj => (hPointwiseEstimate4 j hj).neg_deg_le
    rw [← fiber_D_eq_sum_neg_step_degree d E hp] at hTotal
    linarith [d.D_nonneg (finite_basic_h_fiber_of_ne_zero E.toData2 E.fin (show intPairToRat p ≠ 0 from cast_coprime_pair_ne_zero ℚ hp))]
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact total fun j hj => (hPointwiseEstimate4 j hj).val_sum_le_log_card s
  · refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Finset.mul_sum ..).symm) (by positivity)
    exact Finset.sum_le_sum fun j hj => (hPointwiseEstimate4 j hj).controlled_approx_of_same_point P ⟨E', h⟩

end PrimeDefects2
end AuxiliaryTheory
