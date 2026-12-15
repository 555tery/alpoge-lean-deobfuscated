/- Reading edition
Proves numerical estimates for initial and subsequent elimination stages, geometric growth
of vanishing orders, degree requirements and rescaling of nonnegative weights.
-/

module
public import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure

@[expose] public section

noncomputable section
namespace ArithmeticCore.HeightElimination

theorem initial_weight_add_margin_le {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤
      T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hsLeMul : s ≤ s * w := le_mul_of_one_le_right hs hw
  have hBoundNonneg : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hBoundNonneg)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have h6 : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤
      (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have hOneLeDMulT : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) hOneLeDMulT
  have hMulLe33 := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith

theorem successor_weight_add_height_le {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have hoLeDMulO : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have hdKappaNonneg : 0 ≤ d * κ := by positivity
  have hEightLeG : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 hdKappaNonneg
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have hMulLe33 := mul_le_mul_of_nonneg_left h7 h0
  have hMulLeG := mul_le_mul_of_nonneg_left hEightLeG h0
  have hMulNonneg := mul_nonneg h0 hS0
  nlinarith

theorem scaled_sum_le_next_order {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, degreeStepFactor d κ (i + 1) ≤ degreeStepFactor d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : degreeStepFactor d κ (j + 1 + 1) = 8 * d * degreeStepFactor d κ (j + 1) := by unfold degreeStepFactor; ring
    have := Nat.le_mul_of_pos_left (degreeStepFactor d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem geometric_order_mono {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : degreeStepFactor d κ i ≤ degreeStepFactor d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem first_order_le_successor_order {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ degreeStepFactor d κ (j + 1) := by
  have := geometric_order_mono hd κ (show 1 ≤ j + 1 by omega)
  rwa [degreeStepFactor, pow_one] at this

theorem required_degree_lower_bounds {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ requiredDegree d r s l m κ ∧ 50 * d ≤ requiredDegree d r s l m κ ∧ ∀ j < d + 1, dyadicPairEntry d s l m κ j ≤ requiredDegree d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < baseMultiplicity m * (l + s + 1) + degreeStepFactor d κ (d + 1) := by unfold baseMultiplicity; positivity
  have h2 : 100 * d * r ^ 4 ≤ requiredDegree d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : baseMultiplicity m * (l + s + 1) + degreeStepFactor d κ (d + 1) ≤ requiredDegree d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (geometric_order_mono hd κ hj.le)

theorem stage_weight_div (d r s l m κ : ℕ) (ω : AuxVar2 r → ℝ) {J : ℝ} (hIndexJ : 0 < J) (j : ℕ) :
    indicatorWeight d r s l m κ (fun x => ω x / J) j = indicatorWeight d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [indicatorWeight]; ring
  | succ j => simp only [indicatorWeight, max_div_div_right hIndexJ.le]; ring

theorem stage_weight_nonneg {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : AuxVar2 r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ indicatorWeight d r s l m κ ω j := by
  have h1 := h AuxVar2.prodA
  have h2 := h AuxVar2.base_specialization
  have h3 := h AuxVar2.unitA
  have h4 := h AuxVar2.unitB
  have h5 := h AuxVar2.c
  have h6 := h AuxVar2.m
  have h7 : 0 ≤ max (ω AuxVar2.a) (max (ω AuxVar2.b) (ω AuxVar2.c)) := (h AuxVar2.a).trans (le_max_left _ _)
  have hMulLe33 : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [indicatorWeight]; positivity
  | succ j => simp only [indicatorWeight]; positivity

theorem eight_mul_degree_le_exponent (d t : ℕ) : 8 * d ≤ exponentR d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold exponentR
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem twice_s_add_one_le_length (s d t : ℕ) : 2 * s + 1 ≤ certificateScaleIndex s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold certificateScaleIndex
  rw [mul_assoc]
  omega

end ArithmeticCore.HeightElimination
