/- Reading edition
Derives bounded filtration laws from a transfer hypothesis using active key bounds, degree
scaling and invariance of centered norms under renaming.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

namespace UniversalFiltrationBounds

variable {A : LocalExpansionData} {n : ℕ}

theorem indicator_is_integer_step_one (U : A.M.Sub Unit) : LocalModels.IsIntegerStep (Filtration2.indicator2 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, Filtration2.step_indicator_of_nonpos U (by norm_num),
    Filtration2.step_indicator_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Filtration2.step_indicator, h₀, h₁]

theorem D_nat_smul (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.D_smul_translate (N : ℝ≥0) 0 y
  rw [Filtration2.translate_zero] at e
  rw [e, NNReal.coe_natCast]

theorem norm_truncation_modular_action (g : finiteRenamingGroup) (y : A.M.F) : norm2 (A.toEquivariantModel.modularAction g y).center2 = norm2 y.center2 := by
  have e : (A.toEquivariantModel.modularAction g y).center2 = A.toEquivariantModel.modularAction g y.center2 := by
    rw [Filtration2.center2, A.toEquivariantModel.degree_actOn]; rfl
  rw [e, MetricCone.norm2, MetricCone.norm2, ← (A.toEquivariantModel.isometry_actOn g).dist_eq y.center2 0,
    A.toEquivariantModel.actOn_zero]

end UniversalFiltrationBounds

namespace ValueContext.Admissible6
variable {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (h : K.Admissible6)
include h

private theorem size_log_cost_le_initial_degree : K.S.sizeLogCost ≤ K.D₀ :=
  h.sizeLogCost.trans ((div_le_self h.j_pos.le (h.one_le_lam_pow 60)).trans h.low.2.2.1)

private theorem active_keys_bounded_of_scaled_bounds {c : ℕ} {y : A.M.F} (hy : K.HasScaledBounds c y) (hc : c ≤ K.Q ^ 200) :
    K.S.ActiveKeysBounded y := by
  obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have hOneLeRho13 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_one_le_and_coe
  refine ⟨compatibility_of_successive_data, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.D_pos2.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_real_pos 200).le hOneLeRho13) h.D_pos2.le
    _ ≤ K.S.Db := h.low.2.1

private theorem active_keys_bounded_of_tower_bounds {y : A.M.F} (hy : K.TowerSandwichBounds y) : K.S.ActiveKeysBounded y := by
  obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
  have hRhoNonneg13 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.Q_lower_bound; omega) (by norm_num)
  refine ⟨compatibility_of_successive_data, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_mono2 (by norm_num)) hRhoNonneg13)
          h.D_pos2.le
    _ ≤ K.S.Db := h.low.2.1

private theorem bounded_filtration_laws_of_transfer (transfer : HeightTransfer2) : FiltrationBoundLaws K := by
  have hProp := h.D_pos2
  have hRhoNonneg13 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hOneLeRho13 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_one_le_and_coe
  have sizeLogCost := h.size_log_cost_le_initial_degree
  refine ⟨fun c y hy hc => h.active_keys_bounded_of_scaled_bounds hy hc, ?mid, fun y hy => h.active_keys_bounded_of_tower_bounds hy, ?mono, ?mv, ?box,
    ?smul, ?hCardBound4, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨compatibility_of_successive_data, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' hProp.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_real_pos 10).le hOneLeRho13) hProp.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    exact ⟨compatibility_of_successive_data, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) hProp.le)⟩
  case mv =>
    intro g y compatibility_of_successive_data
    have hD : A.D (g • y) = A.D y := A.D_modularAction g compatibility_of_successive_data
    refine ⟨hD, UniversalFiltrationBounds.norm_truncation_modular_action g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hDMem2⟩ := hy
      exact ⟨compatibility_of_successive_data.modularAction g, FiltrationApproximation.isIntegerStep_modularAction hI g, hD ▸ hDMem2⟩
    · obtain ⟨-, hI, hDMem2⟩ := hy
      exact ⟨compatibility_of_successive_data.modularAction g, FiltrationApproximation.isIntegerStep_modularAction hI g, hD ▸ hDMem2⟩
    · obtain ⟨-, hI, hDMem2⟩ := hy
      exact ⟨compatibility_of_successive_data.modularAction g, FiltrationApproximation.isIntegerStep_modularAction hI g, hD ▸ hDMem2⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.Q_lower_bound; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.active_keys_bounded_of_scaled_bounds hy hc) (h.active_keys_bounded_of_scaled_bounds hy' hc')).1
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    obtain ⟨hBox, hI', hD'⟩ := hy'
    refine ⟨compatibility_of_successive_data.box hBox, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    refine ⟨compatibility_of_successive_data.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [UniversalFiltrationBounds.D_nat_smul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case hCardBound4 =>
    intro y hy
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    refine ⟨compatibility_of_successive_data.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, UniversalFiltrationBounds.D_nat_smul]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    exact ⟨compatibility_of_successive_data.2 l, (K.S.additionLawsExistIff.box.step y _ l compatibility_of_successive_data hI).trans hD⟩
  case ind =>
    intro N T x hT hTCond hN hx
    have hDepth := h.active_keys_bounded_of_scaled_bounds hx (h.one_le_Q_pow 200)
    obtain ⟨fx, hfxMem, hfxSpec⟩ := hx
    have hFinBasic : A.isFiniteBasic ((N : ℝ≥0) • Filtration2.indicator2 T) := (LocalExpansionData.isFiniteBasic.indicator2 hT).smul _
    have hIntStep : LocalModels.IsIntegerStep ((N : ℝ≥0) • Filtration2.indicator2 T : A.M.F) (N * 1) :=
      (UniversalFiltrationBounds.indicator_is_integer_step_one T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have hQ9Nonneg : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.prime_pow_real_pos 9).le hProp.le
    have hDBound : A.D ((N : ℝ≥0) • Filtration2.indicator2 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [UniversalFiltrationBounds.D_nat_smul, A.D_boolIndicator]
      calc (N : ℝ) * -A.indexWeight T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left hTCond (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' hQ9Nonneg
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have hQ9LeQ10 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_mono2 (by norm_num)) hRhoNonneg13) hProp.le
    have hTwoLeQ10 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.hundred_mul_pow_le_pow_nat (i := 0) (j := 10) (by norm_num))
    have hRhoLe : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have hGood : K.TowerSandwichBounds ((N : ℝ≥0) • Filtration2.indicator2 T) :=
      ⟨hFinBasic, hIntStep.mono (by rw [mul_one]; exact hN.trans hRhoLe), hDBound.trans hQ9LeQ10⟩
    refine ⟨hGood, ?_⟩
    have hB := (transfer K.S x _ hDepth (h.active_keys_bounded_of_tower_bounds hGood)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hTwoLeQ10
    refine ⟨fx.box hFinBasic, (hfxMem.box hIntStep).mono (by omega), ?_⟩
    have hD0Le : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left hProp.le (one_le_mul_of_one_le_of_one_le (h.one_le_lam_pow 9) hOneLeRho13)
    have hHundred : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.hundred_mul_pow_le_pow (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e hRhoNonneg13) hProp.le
    rw [Nat.cast_one, one_mul] at hfxSpec
    linarith
  case zero =>
    refine ⟨LocalExpansionData.isFiniteBasic.topPath, by rw [zero_mul]; exact LocalModels.IsIntegerStep.topPath, ?_⟩
    rw [A.D_zero, Nat.cast_zero, zero_mul]

end ValueContext.Admissible6

theorem value_context_transfer_reduction : heightTransferImplication := fun transfer _ _ _ h => h.bounded_filtration_laws_of_transfer transfer

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
