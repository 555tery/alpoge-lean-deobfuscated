/- Reading edition
Establishes Lipschitz estimates for adjusted degrees, identifies the contribution of
scaled indicator filtrations and bounds the error in box sum subadditivity.
-/

import P.ExplicitBounds.L.LocalDegreeEstimateStatements
import P.Auxiliary.E.EnvelopeRayPairingIntegral
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithBounds.LocalDegreeBounds
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

private theorem busemann_indicator_eq_local_height {A : ArithmeticModel} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).volume3 n = 0) : (A.pl q).b (Filtration2.indicator2 T) n = A.localHeight q T n := by
  have e : (fun a => A.localHeight q ((Filtration2.indicator2 T).step a) n) =
      (Set.Ioc 0 1).indicator fun _ => A.localHeight q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Filtration2.step_indicator_of_nonpos T h₀, localHeight_top_of_volume_zero q hn,
        Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Filtration2.step_indicator_of_pos_le_one T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Filtration2.step_indicator_of_one_lt T h₁, localHeight_bot q n,
        Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  have fin : (Set.range (Filtration2.indicator2 T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [Filtration2.step_indicator_of_nonpos T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [Filtration2.step_indicator_of_pos_le_one T h₀ h₁]
    · simp [Filtration2.step_indicator_of_one_lt T h₁]
  rw [b_eq_integral_localHeight q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

private theorem busemann_zero_eq_zero {A : ArithmeticModel} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).busemann_smul_shift 0 0 (0 : A.M.F) n
  rwa [Filtration2.translate_zero, MetricCone.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem local_lipschitz_bounds : LocalLipschitzBounds := by
  intro A d q n n' hn hn'
  have hLogBound28 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := Closed2.PureLift.abs_heightAt_sub_le_dist (T := (A.pl q).T) (A.pure2 q T).1 n n'
    simp only [adjustedDegree3, localHeight]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hLogBound28]
    exact mul_le_mul_of_nonneg_left h hLogBound28
  · have h := ((A.pl q).center_properties y 0).2.2.2.2 n n' hn hn'
    rw [busemann_zero_eq_zero, busemann_zero_eq_zero, sub_zero, sub_zero, Filtration2.truncation_zero] at h
    simp only [adjustedFiltrationDegree]
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg hLogBound28, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h hLogBound28
  · have h := ((A.pl q).center_properties (Filtration2.indicator2 S) (Filtration2.indicator2 T)).2.2.2.2 n
      ImportedChain.o hn (A.pl q).height_origin
    rw [(A.pl q).busemann_origin, (A.pl q).busemann_origin, sub_zero, sub_zero, busemann_indicator_eq_local_height q S hn,
      busemann_indicator_eq_local_height q T hn] at h
    have hc : dist (Filtration2.indicator2 S).center2 (Filtration2.indicator2 T).center2 ≤ √(ValuedLattice.dist2 S T) := by
      refine (Filtration2.dist_truncation_le (A.pl q).mass_eq_one _ _).trans_eq ?_
      rw [← Filtration2.dist_indicator_sq, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.D_nonneg hy
    have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl q).abs_busemann_le y n)) hLogBound28
    simp only [adjustedFiltrationDegree]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).inner_le_busemann y w).1 hLogBound28
    simp only [adjustedFiltrationDegree]
    linarith

theorem indicator_and_box_sum_bounds : IndicatorAndBoxSumBounds := by
  intro A d q n hn
  have hLogBound28 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR hCond hCondAux hy hz => ?_⟩
  · have hD := d.D_smul_translate c 0 (Filtration2.indicator2 T)
    have hb := (A.pl q).busemann_smul_shift c 0 (Filtration2.indicator2 T) n
    rw [Filtration2.translate_zero] at hD hb
    simp only [adjustedFiltrationDegree, adjustedDegree3, hD, hb, d.D_boolIndicator, busemann_indicator_eq_local_height q T hn]
    ring
  · have hy' : GridBounded y 1 R := grid_bounded_one_iff_integer_step.2 hy
    have hz' : GridBounded z 1 R := grid_bounded_one_iff_integer_step.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) hCond hCondAux hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.local_b_add_sub_defect_le one_pos hCond hCondAux hy' hz' q n hn) hLogBound28
    have part := (d.summable_log_mul_map_vector one_pos hCond hCondAux hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (map_vector_nonneg ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [DegreeTheory.boxDegreeDefect] at box
    simp only [mul_add, mul_sub] at col
    simp only [adjustedFiltrationDegree]
    linarith

end ArithBounds.LocalDegreeBounds
