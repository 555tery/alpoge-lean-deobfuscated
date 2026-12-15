/- Reading edition
Combines height transfer and a lifting hypothesis involving two index sets with centered
norm and scaling estimates for iteration under a retention condition.
-/

import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2
import P.NumberFields.R.RelativeNearInvarianceAmplification

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

namespace IteratedLiftingWithRetainedIndices

private theorem centered_add_centered6 {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) :
    u.center2 ⊞₂ v.center2 = (u ⊞₂ v).center2 := by
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate_translate, Filtration2.degree_box, neg_add_rev]

private theorem norm_centered_add_smul_le_twice {A : LocalExpansionData} (g : finiteRenamingGroup) (y : A.M.F) :
    MetricCone.norm2 (y ⊞₂ g • y).center2 ≤ 2 * MetricCone.norm2 y.center2 := by
  have hg : dist (g • y).center2 0 = dist y.center2 0 := by
    change dist (A.toEquivariantModel.modularAction g y).center2 0 = _
    rw [Filtration2.center2, Filtration2.center2, A.toEquivariantModel.degree_actOn]
    change dist (A.toEquivariantModel.modularAction g (y.translate2 (-y.mean2))) 0 = _
    calc _ = dist (A.toEquivariantModel.modularAction g (y.translate2 (-y.mean2))) (A.toEquivariantModel.modularAction g 0) := by
          rw [A.toEquivariantModel.actOn_zero]
      _ = _ := (A.toEquivariantModel.isometry_actOn g).dist_eq _ _
  have hb := MetricCone.dist_box_eq_of_compatible y.center2 (g • y).center2 0 0
  rw [MetricCone.box_zero] at hb
  unfold MetricCone.norm2
  rw [← centered_add_centered6]
  linarith

private theorem sqrt_two_div_pow_eq_div_pow_succ (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end IteratedLiftingWithRetainedIndices

open IteratedLiftingWithRetainedIndices in
theorem iterated_lifting_with_retained_indices : weightBoundIterationStep := by
  intro hT hSumHeight A n S I₀ I Φ j₀ h a₀ a₁ a' μ hI keep hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.additionLawsExistIff.nonneg
  have hSizeCostNonneg : 0 ≤ S.sizeLogCost := by unfold IntervalDimensionModel.sizeLogCost; positivity
  have hTranslateNonneg : 0 ≤ S.translateWitt := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨compatibility_of_successive_data, ly, hDefinable5⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.ActiveKeysBounded y := ⟨compatibility_of_successive_data, ly.mono hρ, by linarith⟩
    have hDist8 := (hSumHeight S I₀ I y δ e m hI low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.translateWitt := by linarith
    have hle := hΦ.le y _ low hε fun l => hDist8 (h l) (keep l)
    have k1_2 : a₁ * (2 * δ + 2 * e + S.translateWitt) ≤ a₁ * (2 * δ + 2 * (e + S.translateWitt)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨compatibility_of_successive_data, ly, hDefinable5⟩ := hy
    have hDNonneg : 0 ≤ A.D y := A.D_nonneg compatibility_of_successive_data
    have hRhoLeWidth : ρ ≤ S.depth5 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have hDoubleRhoBound : 2 ^ j * (2 * ρ) ≤ S.depth5 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hPowBound : 2 ^ j * ((2 * D + S.sizeLogCost) + S.sizeLogCost) ≤ S.Db := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.sizeLogCost) + S.sizeLogCost) = 2 ^ (j + 1) * (D + S.sizeLogCost) := by ring
      rw [e2]; exact hD
    have hDLeDominated : D + S.sizeLogCost ≤ S.Db := by nlinarith
    have low : S.ActiveKeysBounded y := ⟨compatibility_of_successive_data, ly.mono hRhoLeWidth, by linarith⟩
    obtain ⟨⟨g, hoff, hLocalEstimate⟩, -⟩ := hSumHeight S I₀ I y δ e m hI low hsym
    have fg : A.isFiniteBasic (g • y) := compatibility_of_successive_data.modularAction g
    have hStepGy : LocalModels.IsIntegerStep (g • y) ρ := EffectiveMixedShimuraModelForm.FiltrationApproximation.isIntegerStep_modularAction ly g
    have Dg : A.D (g • y) = A.D y := A.D_modularAction g compatibility_of_successive_data
    have hActiveGy : S.ActiveKeysBounded (g • y) := ⟨fg, hStepGy.mono hRhoLeWidth, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low hActiveGy
    have hb := hΦ.box y (g • y) low hActiveGy
    have hi := hΦ.inv g y hoff low
    have hStepBox : LocalModels.IsIntegerStep (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box hStepGy
    have hDBoxLe : A.D (y ⊞₂ g • y) ≤ 2 * D + S.sizeLogCost := by linarith
    have hTwoENonneg : 0 ≤ 2 * e + S.translateWitt := by linarith
    have hSqrtTwoDeltaNonneg : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.levelBounds3 + ((j : ℝ) + 1) * S.levelBounds3 < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.sizeLogCost) (√2 * δ) (2 * e + S.translateWitt) (m + S.levelBounds3)
      ⟨compatibility_of_successive_data.box fg, hStepBox, hDBoxLe⟩ hDoubleRhoBound hPowBound hLocalEstimate hSqrtTwoDeltaNonneg hTwoENonneg hm'
    rw [sqrt_two_div_pow_eq_div_pow_succ] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := MetricCone.norm2 y.center2
    have hY : 0 ≤ Y := MetricCone.normOf_nonneg _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have k1_2 : (a₀ + j * a') * MetricCone.norm2 (y ⊞₂ g • y).center2 ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (norm_centered_add_smul_le_twice g y) hc
    have haYNonneg : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end ArithmeticCore.NumberFields.SlopeEstimates
