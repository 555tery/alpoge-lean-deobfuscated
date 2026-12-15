/- Reading edition
Records the numeric parameter sets of the two-stage construction, defines derived depths,
layer sizes, frames and cost budgets from them, and lists the arithmetic side conditions
they must satisfy.
-/

module

public import P.Auxiliary.V.ValuationExtensionsAndGadgetReduction
public import P.Auxiliary.T.TensorContractionsAndFrameBounds
public import P.Auxiliary.C.CellwiseApproximationContradiction
public import P.Auxiliary.U.UniformBoxBoundFromSpreadGain

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure ConstParams where
  (a e K n₀ cp : ℕ)
structure AuxConstants where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure ParameterSet where
  (T' l H π b q baseScale2 firstRadius layoutScale k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co coefficientScale no γ₁ zetaEq σ₁ q₁ I₂ RoutingDataIndex thirdScaleBound secondaryScale γ₂ alphaBound σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ firstScale secondScaleBound localScale firstScaleBound Λ sizeFactor x₂ d levelStepCount W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n primeScale c₁ c c₂ g m₁ m₃ branchSize w finalScale : ℕ)
  D_pos : 0 < D

namespace ParameterSet
variable (k : ConstParams) (choiceData : AuxConstants) (P : ParameterSet)
abbrev T := P.T' + (P.l + 1)
abbrev BlockIndex := Fin P.W₀ × BinaryVector (P.T₂ + P.l₂)
abbrev FirstGadget := TaggedExpansionIndex (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.zetaEq (P.l + 1) (0 + k.a + 1)
abbrev FirstSlots := DyadicOutputIndex (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev FirstLayer := P.FirstGadget k ⊕ P.FirstSlots k × BinaryVector (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev SecondLayer := TaggedExpansionIndex (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.alphaBound P.l₂ (P.α k + k.a + 1) ⊕
  DyadicOutputIndex (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × BinaryVector P.l₂
abbrev toLayout (ε : BinaryVector P.T' × BinaryVector (P.l + 1) ≃+ BinaryVector P.T)
    (ψ : (BinaryVector P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → BinaryVector P.T × Fin (P.H + 1) × Fin P.π →
      BinaryVector P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.baseScale2))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.firstRadius × Bool ⊕ Fin P.layoutScale ↪ BinaryVector P.T) : LayeredLayout :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.baseScale2, P.firstRadius, P.layoutScale, P.k₀, ε, P.BlockIndex,
      P.FirstGadget k, P.FirstSlots k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def totalDepth := P.i₁ k + (P.H + 1) * P.k₁ k
def Frame2 : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.firstScale else if j <
    P.totalDepth k then P.secondScaleBound else P.h,
  P.D, P.s, P.Δ, P.D_pos⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * size2 (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def firstGadgetSize := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * size2 (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def secondScale := 2 ^ (k.a * P.I₂) * P.n₂ k
def secondGadgetSize := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * size2 (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.alphaBound + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def sideBound (b : Bool) := cond b P.firstScaleBound P.localScale
def firstLayerVolume := 2 ^ (P.T₂ + P.l₂) * card (P.FirstLayer k)
def budget (b : Bool) := 2 * P.sideBound b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.secondScale k +
  10 ^ 6 * (P.sideBound b * card (P.SecondLayer k) + P.firstLayerVolume k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def blockCost := P.W₀ * P.localScale + P.sizeFactor * P.firstScaleBound
def firstCost := card P.BlockIndex * card (P.FirstSlots k) * 2 ^ (P.l + 1)
def p₁ : BoxBudget := ⟨0, 0, P.firstCost k, 0, P.firstCost k⟩
def p₂ : BoxBudget := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.budget k false + P.localScale * card (P.SecondLayer k) +
    P.secondScale k + (k.e * P.I₂ + 1) * P.T) +
    P.sizeFactor * (P.budget k true + P.firstScaleBound * card (P.SecondLayer k) + P.secondScale k +
        P.firstLayerVolume k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.secondScale k + P.localScale * card (P.SecondLayer k) + 3 * P.T) +
    P.sizeFactor * (P.secondScale k + P.firstLayerVolume k + P.firstScaleBound * card (P.SecondLayer k) + 3 * P.T)⟩
def p₃ : BoxBudget := ⟨1, P.blockCost * P.levelStepCount, 10 * (P.blockCost * P.levelStepCount + 1), 0,
    P.blockCost * P.levelStepCount + 1⟩
def pre : BoxBudget := P.p₁ k + (P.p₂ k + P.p₃)
def logT := Nat.log 2 P.T + 1
def stageCost (u : ℕ) : BoxBudget := spreadBudget choiceData.C₂ choiceData.K P.logT P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def secondVolume := P.secondScale k + P.firstLayerVolume k
def finalCost : BoxBudget := ⟨P.lam, P.z ^ 2 * P.lam * choiceData.K * P.v, P.z ^ 2 * P.lam * choiceData.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def boxFinset : BoxBudget := P.stageCost choiceData (2 ^ (P.l + 1)) + (P.stageCost choiceData (P.secondVolume k) + P.finalCost choiceData)
def p : BoxBudget := P.boxFinset k choiceData + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.totalDepth k + 1 + (P.H + 1) * (P.p k choiceData).f670928
abbrev combinedValue (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.block2 (P.totalDepth k + 1) ((P.H + 1) * (P.p k choiceData).f670928) φ).sum2 (Val.block2 0 (P.totalDepth k +
      1) (centeredExponentDecoder P.d))
end ParameterSet

structure Orthogonal2 (k : ConstParams) (choiceData : AuxConstants) (P : ParameterSet) : Prop where
  one_le_I_one : 1 ≤ P.I₁
  three_le_two_pow_I_one : 0 + 3 ≤ 2 ^ P.I₁
  one_le_Co : 1 ≤ P.Co
  K_mul_Co_le_first_aux_constant : k.K * P.Co ≤ P.coefficientScale
  first_cubic_bound_le_no : k.n₀ * (P.Co + P.coefficientScale) ^ 3 ≤ P.no
  no_dvd_two_pow_l_succ : P.no ∣ 2 ^ (P.l + 1)
  K_mul_no_le_two_pow_l_succ : k.K * P.no ≤ 2 ^ (P.l + 1)
  first_scaled_no_le_D_one : k.K * (P.Co + P.coefficientScale) * P.no ≤ P.D₁
  one_le_gamma_one : 1 ≤ P.γ₁
  gamma_one_le_two_pow_I_one : P.γ₁ ≤ 2 ^ P.I₁
  first_offset_lt_two_pow_first_width : 6561 + k.a * P.I₁ < 2 ^ P.zetaEq
  scaled_gamma_one_le_two_pow_l_succ : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  first_offset_add_width_le_q_one : 6561 + k.a * P.I₁ + P.zetaEq ≤ P.q₁
  a_add_thousand_le_q_one : 0 + k.a + 1000 ≤ P.q₁
  l_succ_le_q_one : P.l + 1 ≤ P.q₁
  rank_index_count_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.layoutScale) ≤ P.y
  scaled_y_le_two_pow_T_prime : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  scaled_sigma_one_le_n_one : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  first_scale_cost_le_first_height : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) *
      size2 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.firstScale
  first_admissible_scale : (gadgetParams k.K P.Co P.coefficientScale (P.l + 1)).AdmissibleScale P.firstScale (1 *
      (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  first_combined_count_bound : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.layoutScale) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.BlockIndex) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  one_le_y : 1 ≤ P.y
  D_one_pos : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.firstScale
  HH : P.firstScale ≤ P.secondScaleBound
  l1 : 0 < P.q
  routing_lower_bound : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  routing_index_count_le_two_pow_T : (P.H + 1) * P.π + P.firstRadius * 2 + P.layoutScale ≤ 2 ^ P.T
  routing_cost_le_q_mul_overflow : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.baseScale2
  overflow_le_bucket_capacity : P.baseScale2 ≤ (P.H + 1) * P.π
  H_succ_le_two_pow_b : P.H + 1 ≤ 2 ^ P.b
  b_le_T : P.b ≤ P.T
  ten_pow_eight_le_T : 10 ^ 8 ≤ P.T
  b1 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  b2 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.firstRadius * 2 ^ P.T)
  first_index_card_le_two_pow_T : card (P.FirstSlots k) ≤ 2 ^ P.T
  first_construction_cost_le_size : (P.k₀ + k.e * P.I₁ + P.firstRadius + P.layoutScale + (P.H + 1) * (P.π + card P.BlockIndex *
      (2 ^ (k.a * P.I₁ + 1) + card (P.FirstGadget k) + card (P.FirstSlots k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a *
          P.I₁ + 1) * P.γ₁ + P.zetaEq +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.primeScale
  first_size_le_two_pow_T : P.primeScale ≤ 2 ^ P.T
  one_le_I_two : 1 ≤ P.I₂
  alpha_add_three_le_two_pow_I_two : P.α k + 3 ≤ 2 ^ P.I₂
  one_le_second_constant : 1 ≤ P.RoutingDataIndex
  scaled_second_constant_le_aux : k.K * P.RoutingDataIndex ≤ P.thirdScaleBound
  second_cubic_bound_le_block_size : k.n₀ * (P.RoutingDataIndex + P.thirdScaleBound) ^ 3 ≤ P.secondaryScale
  second_block_size_dvd_two_pow_l_two : P.secondaryScale ∣ 2 ^ P.l₂
  scaled_block_size_le_two_pow_l_two : k.K * P.secondaryScale ≤ 2 ^ P.l₂
  second_scaled_block_le_D_one : k.K * (P.RoutingDataIndex + P.thirdScaleBound) * P.secondaryScale ≤ P.D₁
  one_le_gamma_two : 1 ≤ P.γ₂
  gamma_two_le_two_pow_I_two : P.γ₂ ≤ 2 ^ P.I₂
  second_offset_lt_two_pow_second_width : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.alphaBound
  one_le_y_two : 1 ≤ P.y₂ k
  combined_index_card_le_y_two : card (P.FirstLayer k) ≤ P.y₂ k
  scaled_y_two_le_two_pow_T_two : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  scaled_sigma_three_le_n_two : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  second_scale_cost_le_second_height : P.c₂ + P.W₀ * 2 ^ P.T * P.secondScale k * (4 * (k.K * 2 ^ P.l₂ *
      size2 (2 ^ P.l₂)) + 3) + P.s ≤ P.secondScaleBound
  second_admissible_scale : (gadgetParams k.K P.RoutingDataIndex P.thirdScaleBound P.l₂).AdmissibleScale
      P.secondScaleBound (P.W₀ * 2 ^ P.T * P.secondScale k) P.σ₂
  second_combined_count_bound : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.FirstLayer k) * 2 ^ P.T₂)) ≤
      P.localScale * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  second_scaled_n_two_bound : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.firstScaleBound * 2 ^ (k.a * P.I₂ + 1)
  class_counts_le_two_pow_Lambda : ∀ b, 2 * (P.sideBound b * (2 ^ (k.a * P.I₂ + 1) + card (P.SecondLayer k)) +
      P.firstLayerVolume k + 1) ≤ 2 ^ P.Λ
  scaled_n_two_lt_two_pow_Lambda : P.secondScale k < 2 ^ P.Λ
  q_two_le_two_pow_Lambda : P.q₂ k ≤ 2 ^ P.Λ
  scaled_sigma_two_le_sigma_three_mul : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.sizeFactor * 2 ^ P.T)
  ambient_cost_le_x_two : (P.W₀ + P.sizeFactor + 1) * P.T ^ 5 ≤ P.x₂
  x_two_le_two_pow_T : P.x₂ ≤ 2 ^ P.T
  W_zero_mul_scaled_n_two_le_two_pow_T : P.W₀ * P.secondScale k ≤ 2 ^ P.T
  c_add_scaled_cost_le_c_two : P.c + P.firstCost k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.secondGadgetSize k + P.secondGadgetSize k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.SecondLayer k) + (P.totalDepth k + 1) * (P.d + 1) + 3 ≤ P.levelStepCount
  twice_combined_width_bound : 2 * P.blockCost ≤ P.W₃ * 2 ^ (2 * P.levelStepCount)
  combined_cost_le_second_height : P.c + (P.firstCost k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.blockCost *
      P.levelStepCount + 1) * 2 ^ P.T + P.s ≤ P.secondScaleBound
  x1 : 1 ≤ P.C₀
  scaled_C_zero_add_beta_le_C_zero_aux : 32 * (choiceData.x + 1 + 1) * (P.C₀ + choiceData.β) ≤ P.C₀'
  cubic_constant_bound_le_n : choiceData.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  Delta_le_v_zero_mul_two_pow_T : P.Δ ≤ P.v₀ * 2 ^ P.T
  n_pos : 0 < P.n
  n_le_T : P.n ≤ P.T
  scaled_h_le_C_zero_mul_capacity : 256 * choiceData.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  scaled_C_sq_le_C_zero : 512 * choiceData.C ^ 2 ≤ P.C₀
  scaled_C_sq_bound_le_C_zero_aux : 256 * choiceData.C ^ 2 * (choiceData.x + 2) * (P.C₀ + choiceData.β) ≤ P.C₀'
  constant_sum_mul_n_le_D : (P.C₀ + P.C₀' + choiceData.β) * P.n ≤ P.D
  triple_T_pow_le_two_pow_l_succ : (P.T + P.T + P.T) ^ choiceData.C₂ ≤ 2 ^ (P.l + 1)
  scaled_index_count_le_v : (card P.BlockIndex * card (P.FirstSlots k) + (P.π + (P.baseScale2 + (P.firstRadius *
      2 + P.layoutScale)))) * 2 ^ (P.l + 1) ≤ P.v
  three_quarter_pow_mul_l_capacity_le_v : 2 ^ (3 * P.T / 4 + choiceData.C₂) * 2 ^ (P.l + 1) ≤ P.v
  C_two_mul_v_zero_le_v : choiceData.C₂ * P.v₀ ≤ P.v
  C_two_mul_v_le_two_pow_T : choiceData.C₂ * P.v ≤ 2 ^ P.T
  triple_T_pow_le_combined_count : (P.T + P.T + P.T) ^ choiceData.C₂ ≤ P.secondVolume k
  ambient_mul_combined_count_le_v : (P.W₀ + P.sizeFactor) * P.secondVolume k ≤ P.v
  three_quarter_pow_mul_count_le_v : 2 ^ (3 * P.T / 4 + choiceData.C₂) * P.secondVolume k ≤ P.v
  encoding_length_le_T : P.levelStepCount ≤ P.T
  encoding_length_sq_le_z_pow : P.levelStepCount ^ 2 ≤ P.z ^ choiceData.e'
  C_three_le_z : choiceData.C₃ ≤ P.z
  log_T_add_two_pow_le_lam : (Nat.log 2 P.T + 2) ^ choiceData.C₃ ≤ P.lam
  scaled_n_add_log_sq_le_kt : choiceData.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  W_three_encoding_cost_le_v : P.W₃ * 2 ^ (2 * P.levelStepCount) * (P.levelStepCount + 1) ≤ P.v
  half_T_encoding_cost_le_v : 2 ^ (P.T / 2 + 2 * P.levelStepCount + P.kt) * P.T ^ choiceData.C₃ ≤ P.v
  C_three_mul_v_zero_le_v : choiceData.C₃ * P.v₀ ≤ P.v
  z_sq_mul_lam_mul_v_le_two_pow_T : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  two_le_encoding_length : 2 ≤ P.levelStepCount
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → CellContradictionBounds (P.toLayout k ε ψ cn)
      (P.combinedValue k choiceData φ) (P.Frame2 k) (P.p k choiceData) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k choiceData) P.h P.h₀ P.primeScale (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm)
        (P.firstGadgetSize k) P.g P.m₁ P.m₃
    P.branchSize P.w P.finalScale

end
end AuxiliaryTheory.SignedSumProduct
