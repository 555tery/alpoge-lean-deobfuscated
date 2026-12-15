/- Reading edition
Combines integer step bounds, degree estimates, and numerical hypotheses to establish
closure and comparison laws for bounded filtrations.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ}

theorem isIntegerStep_indicator2 (U : A.M.Sub Unit) : LocalModels.IsIntegerStep (Filtration2.indicator2 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, Filtration2.step_indicator_of_nonpos U (by norm_num), Filtration2.step_indicator_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Filtration2.step_indicator, h₀, h₁]

theorem D_nsmul (N : ℕ) (y : A.M.F) : d.D ((N : ℝ≥0) • y) = N * d.D y := by
  have e := d.D_smul_translate (N : ℝ≥0) 0 y
  rw [Filtration2.translate_zero] at e
  rw [e, NNReal.coe_natCast]

theorem neg_deg_step_le {y : A.M.F} {R : ℕ} (compatibility_of_successive_data : A.isFiniteBasic y) (hy : LocalModels.IsIntegerStep y R) (l : ℤ) :
    -d.deg (y.step l) ≤ d.D y := by
  have sum := d.adjustedD_eq_neg_sum (ArithmeticModel.LocalPointData.triv A) compatibility_of_successive_data hy
  simp only [d.adjustedD_triv, d.adjustedDegree_triv] at sum
  rw [sum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (f := fun i : ℤ => -d.deg (y.step i))
      (fun i _ => neg_nonneg.2 (d.nonpos _ (compatibility_of_successive_data.2 _))) hl
  · have zero : -d.deg (y.step l) = 0 := by
      rcases le_or_gt l (-(R : ℤ)) with hle | hgt
      · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
        rw [hy.2.1] at mono
        rw [top_le_iff.1 mono, d.deg_top, neg_zero]
      · have hR : (R : ℤ) + 1 ≤ l := by
          by_contra hc
          exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
        have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
        rw [hy.2.2] at mono
        rw [le_bot_iff.1 mono, d.deg_bot, neg_zero]
    rw [zero]
    exact Finset.sum_nonneg fun i _ => neg_nonneg.2 (d.nonpos _ (compatibility_of_successive_data.2 _))

theorem defect_sum_le_add_quadratic {C : ℝ} (hC : d.BoxDefectLowerBound C) {y z : A.M.F} {R : ℕ} (hR : 1 ≤ R) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z)
    (hy : LocalModels.IsIntegerStep y R) (hz : LocalModels.IsIntegerStep z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  have h := d.adjustedD_boxplus_le (ArithmeticModel.LocalPointData.triv A) hC one_pos (by exact_mod_cast hR) compatibility_of_successive_data hFixedPair (grid_bounded_one_iff_integer_step.2 hy)
    (grid_bounded_one_iff_integer_step.2 hz)
  simpa only [d.adjustedD_triv] using h

namespace ValueContext.Admissible6
variable {K : ValueContext d n} (h : K.Admissible6)
include h

theorem tower_error_le : K.S.c₀ * K.S.depth5 * Real.log (2 * K.S.depth5 / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.S.c₀ := K.S.hA.nonneg
  have hOneLeRes : (1 : ℝ) ≤ K.S.depth5 := by exact_mod_cast K.S.one_le
  have hLogLe : Real.log (2 * K.S.depth5 / 1) ≤ 2 * K.S.depth5 := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hDivLeJ : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self h.j_pos.le (h.one_le_lam_pow 60)
  calc K.S.c₀ * K.S.depth5 * Real.log (2 * K.S.depth5 / 1) ≤ K.S.c₀ * K.S.depth5 * (2 * K.S.depth5) :=
        mul_le_mul_of_nonneg_left hLogLe (mul_nonneg c0 (Nat.cast_nonneg _))
    _ = 2 * K.S.c₀ * (K.S.depth5 : ℝ) ^ 2 := by ring
    _ ≤ K.D₀ := h.sizeLogCost.trans (hDivLeJ.trans h.low.2.2.1)

theorem is_integer_step_in_width_of_mul_rho {y : A.M.F} {c : ℕ} (hy : LocalModels.IsIntegerStep y (c * K.ρ)) (hc : c ≤ K.Q ^ 60) : LocalModels.IsIntegerStep y K.S.depth5 :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

theorem mul_degree_le_height_bound {c : ℕ} (hc : c ≤ K.Q ^ 60) : (c : ℝ) * K.D₀ ≤ K.S.Db := by
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 60 := by exact_mod_cast hc
  have hRhoGe3 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_one_le_and_coe
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.d_zero_pos.le
    _ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_real_pos 60).le hRhoGe3) h.d_zero_pos.le
    _ ≤ K.S.Db := h.low.2.1

theorem value_context_scale_bounds : BoundedFiltrationLaws K := by
  have hProp := h.d_zero_pos
  have hRhoNonneg : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hRhoGe3 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_one_le_and_coe
  refine ⟨?low, ?mid, ?reverse3, ?mono, ?mv, ?box, ?smul, ?hCardBound4, ?step, ?ind, ?zero⟩
  case low =>
    intro c y hy hc
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    exact ⟨compatibility_of_successive_data, h.is_integer_step_in_width_of_mul_rho hI hc, hD.trans (h.mul_degree_le_height_bound hc)⟩
  case mid =>
    intro c y hy hc
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨compatibility_of_successive_data, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' hProp.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_real_pos 10).le hRhoGe3) hProp.le
  case reverse3 =>
    intro y hy
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    have q : K.Q ^ 10 ≤ K.Q ^ 60 := Nat.pow_le_pow_right (by have := h.Q_lower_bound; omega) (by norm_num)
    refine ⟨compatibility_of_successive_data, h.is_integer_step_in_width_of_mul_rho hI q, hD.trans ?_⟩
    calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_mono2 (by norm_num)) hRhoNonneg) hProp.le
      _ ≤ K.S.Db := h.low.2.1
  case mono =>
    intro c c' y hy hcc
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    exact ⟨compatibility_of_successive_data, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) hProp.le)⟩
  case mv =>
    intro g y compatibility_of_successive_data
    have hD : d.D (g • y) = d.D y := d.D_modularAction g compatibility_of_successive_data
    refine ⟨hD, MidpointSplitting.norm_truncation_modular_action g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hLast9⟩ := hy
      exact ⟨compatibility_of_successive_data.modularAction g, FiltrationApproximation.isIntegerStep_modularAction hI g, hD ▸ hLast9⟩
    · obtain ⟨hI, hLast9⟩ := hy
      exact ⟨FiltrationApproximation.isIntegerStep_modularAction hI g, hD ▸ hLast9⟩
    · obtain ⟨-, hI, hLast9⟩ := hy
      exact ⟨compatibility_of_successive_data.modularAction g, FiltrationApproximation.isIntegerStep_modularAction hI g, hD ▸ hLast9⟩
  case box =>
    intro c c' y y' hy hy' hcc
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    obtain ⟨hCBound, hI', hD'⟩ := hy'
    have hc : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right _ _) hcc
    have hc' : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left _ _) hcc
    have hB := defect_sum_le_add_quadratic K.S.hA.box K.S.one_le compatibility_of_successive_data hCBound (h.is_integer_step_in_width_of_mul_rho hI hc) (h.is_integer_step_in_width_of_mul_rho hI' hc')
    refine ⟨compatibility_of_successive_data.box hCBound, (hI.box hI').mono (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    have sizeLogCost := h.tower_error_le
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    refine ⟨compatibility_of_successive_data.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [D_nsmul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case hCardBound4 =>
    intro y compatibility_of_successive_data hy
    obtain ⟨hI, hD⟩ := hy
    refine ⟨compatibility_of_successive_data.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, D_nsmul]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2
  case step =>
    intro c y l hy
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    exact ⟨compatibility_of_successive_data.2 l, (neg_deg_step_le compatibility_of_successive_data hI l).trans hD⟩
  case ind =>
    intro N T x hT hTSpec hN hx
    obtain ⟨fx, hFxBasic, hFxBound⟩ := hx
    have hFinite : A.isFiniteBasic ((N : ℝ≥0) • Filtration2.indicator2 T) := (ArithmeticModel.isFiniteBasic.indicator2 hT).smul _
    have hFiltration : LocalModels.IsIntegerStep ((N : ℝ≥0) • Filtration2.indicator2 T : A.M.F) (N * 1) := (isIntegerStep_indicator2 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have hQ9Nonneg : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.prime_pow_real_pos 9).le hProp.le
    have hDBound : d.D ((N : ℝ≥0) • Filtration2.indicator2 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [D_nsmul, d.D_boolIndicator]
      calc (N : ℝ) * -d.deg T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_left hTSpec (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' hQ9Nonneg
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have hQ9LeQ10 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_mono2 (by norm_num)) hRhoNonneg) hProp.le
    have hTwoLeQ10 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (h.hundred_mul_q_pow_le_of_lt (i := 0) (j := 10) (by norm_num))
    have hRhoLe : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨⟨hFinite, hFiltration.mono (by rw [mul_one]; exact hN.trans hRhoLe), hDBound.trans hQ9LeQ10⟩, ?_⟩
    have hq : (1 : ℕ) ≤ K.Q ^ 60 := h.one_le_q_pow 60
    have hRhoLe3 : K.ρ ≤ K.S.depth5 := le_trans (Nat.le_mul_of_pos_left _ hq) h.low.1
    have hB := defect_sum_le_add_quadratic K.S.hA.box K.S.one_le fx hFinite (hFxBasic.mono (by rw [one_mul]; exact hRhoLe3))
      (hFiltration.mono (by rw [mul_one]; exact hN.trans hRhoLe3))
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hTwoLeQ10
    refine ⟨fx.box hFinite, (hFxBasic.box hFiltration).mono (by omega), ?_⟩
    have sizeLogCost := h.tower_error_le
    have hD0Le : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left hProp.le (one_le_mul_of_one_le_of_one_le (h.one_le_lam_pow 9) hRhoGe3)
    have hHundred : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.hundred_mul_q_pow_le_of_lt_real (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e hRhoNonneg) hProp.le
    rw [Nat.cast_one, one_mul] at hFxBound
    linarith
  case zero =>
    refine ⟨ArithmeticModel.isFiniteBasic.topPath, by rw [zero_mul]; exact LocalModels.IsIntegerStep.topPath, ?_⟩
    rw [d.D_zero, Nat.cast_zero, zero_mul]

end ValueContext.Admissible6

theorem bounded_filtration_laws : UniversalFiltrationBounds := by
  intro A d n K h
  exact h.value_context_scale_bounds

theorem baseLattice_holds : BaseLatticeReduction := fun _ => bounded_filtration_laws

end ArithmeticCore.E.InfiniteDepthScaling
