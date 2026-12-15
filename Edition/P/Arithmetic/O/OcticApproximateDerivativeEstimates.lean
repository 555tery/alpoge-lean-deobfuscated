/- Reading edition
Develops valuation bounds for approximate differentiation of an eighth-power relation and
derives estimates for its differential expression and associated minors.
-/

import P.Arithmetic.L.LogarithmicDerivativeCrossTerms
import P.Arithmetic.A.AttainedGaussNormCalculus

noncomputable section
namespace ArithmeticCore.GaussNorm.OcticDerivativeEstimates
open ArithmeticCore.ValuationComplexes

variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

def Approx3 (f f' : F) (r : Γ) : Prop := w (δ f - f') ≤ r

variable {w δ}

theorem delta_zero5 (ap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have a := ap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at a
  exact (Valuation.zero_iff w).1 (le_antisymm a zero_le')

theorem approx_delta_self (f : F) (r : Γ) : Approx3 w δ f (δ f) r := by
  simp only [Approx3, sub_self, Valuation.map_zero]; exact zero_le'

theorem approx_mono4 {f f' : F} {r r' : Γ} (h : Approx3 w δ f f' r) (hr : r ≤ r') : Approx3 w δ f f' r' := h.trans hr

theorem approx_add (ap : IsApproximateDerivation2 2 w δ) {f g f' g' : F} {r : Γ} (h1 : Approx3 w δ f f' r) (h2 : Approx3 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : Approx3 w δ (f + g) (f' + g') r := by
  have a := ap.add f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f + g) - (f' + g') = (δ (f + g) - δ f - δ g) + (δ f - f') + (δ g - g') := by ring
  unfold Approx3; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans ?_) h1)) h2)
  rcases le_total (w f) (w g) with h | h
  · rw [max_eq_right h]; exact hg
  · rw [max_eq_left h]; exact hf

theorem approx_mul (ap : IsApproximateDerivation2 2 w δ) {f g f' g' : F} {r1 r2 r : Γ} (h1 : Approx3 w δ f f' r1)
    (h2 : Approx3 w δ g g' r2)
    (h : w 2 * (w f * w g) ≤ r) (hf : w f * r2 ≤ r) (hg : w g * r1 ≤ r) :
    Approx3 w δ (f * g) (f * g' + g * f') r := by
  have a := ap.mul f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f * g) - (f * g' + g * f') =
      (δ (f * g) - f * δ g - g * δ f) + f * (δ g - g') + g * (δ f - f') := by ring
  unfold Approx3; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans h) ?_)) ?_)
  · rw [w.map_mul]; exact (mul_le_mul_right h2 _).trans hf
  · rw [w.map_mul]; exact (mul_le_mul_right h1 _).trans hg

theorem approx_neg (ap : IsApproximateDerivation2 2 w δ) {f f' : F} {r : Γ} (h1 : Approx3 w δ f f' r) (hf : w 2 * w f ≤ r) :
    Approx3 w δ (-f) (-f') r := by
  have a := ap.add f (-f)
  rw [Nat.cast_ofNat, add_neg_cancel, delta_zero5 ap, Valuation.map_neg, max_self] at a
  have e : δ (-f) - -f' = -(0 - δ f - δ (-f)) - (δ f - f') := by ring
  unfold Approx3; rw [e]
  refine (w.map_sub _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]; exact a.trans hf

theorem approx_sub (ap : IsApproximateDerivation2 2 w δ) {f g f' g' : F} {r : Γ} (h1 : Approx3 w δ f f' r) (h2 : Approx3 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : Approx3 w δ (f - g) (f' - g') r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact approx_add ap h1 (approx_neg ap h2 hg) hf (by rwa [Valuation.map_neg])

theorem approx_congr {f g f' g' : F} {r : Γ} (h : Approx3 w δ f f' r) (e : f = g) (e' : f' = g') : Approx3 w δ g g' r := by
  subst e e'; exact h

section bounds2
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem mu_sq_le_mu : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right' hμ
theorem mu_sq_le_one : μ ^ 2 ≤ 1 := (mu_sq_le_mu hε hμ).trans hμ
theorem valuation_two_le_mu : w 2 ≤ μ := hε.trans (mu_sq_le_mu hε hμ)

theorem fourth_pow_sub_bound_and_approx (ap : IsApproximateDerivation2 2 w δ) {x b : F} (hx : w x ≤ 1) (hb :
    w b ≤ 1) (hxb : w (x - b) ≤ μ) :
    w (x ^ 4 - b ^ 4) ≤ μ ^ 2 ∧
      Approx3 w δ (x ^ 4 - b ^ 4) (4 * x ^ 3 * δ x - 4 * b ^ 3 * δ b) (w 2 * μ ^ 2) := by
  have f1 := valuation_two_le_mu hε hμ
  have f2 := mu_sq_le_mu hε hμ
  have e1 : ∀ y : F, w y ≤ 1 → w 2 * w y ≤ w 2 := fun y hy => mul_le_of_le_one_right' hy
  have hXB2 : w (x + b) ≤ μ := by
    rw [show x + b = (x - b) + 2 * b by ring]
    refine (w.map_add _ _).trans (max_le hxb ?_)
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hb).trans f1
  have hSqSum2 : w (x * x + b * b) ≤ μ ^ 2 := by
    rw [show x * x + b * b = (x - b) * (x - b) + 2 * (x * b) by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [w.map_mul, sq]; exact mul_le_mul' hxb hxb
    · rw [w.map_mul, w.map_mul]; exact (mul_le_of_le_one_right' (mul_le_one' hx hb)).trans hε
  have bQ : w ((x + b) * (x * x + b * b)) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hXB2 hSqSum2).trans (mul_le_of_le_one_left' hμ)
  have modifiedWeights : w ((x - b) * ((x + b) * (x * x + b * b))) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hxb bQ).trans (mul_le_of_le_one_left' hμ)
  have ex : x ^ 4 - b ^ 4 = (x - b) * ((x + b) * (x * x + b * b)) := by ring
  refine ⟨ex ▸ modifiedWeights, ?_⟩
  have d1 : Approx3 w δ (x - b) (δ x - δ b) (w 2) :=
    approx_sub ap (approx_delta_self _ _) (approx_delta_self _ _) (e1 _ hx) (e1 _ hb)
  have d2 : Approx3 w δ (x + b) (δ x + δ b) (w 2) :=
    approx_add ap (approx_delta_self _ _) (approx_delta_self _ _) (e1 _ hx) (e1 _ hb)
  have exists_derivation : ∀ y : F, w y ≤ 1 → Approx3 w δ (y * y) (y * δ y + y * δ y) (w 2) := fun y hy =>
    approx_mul ap (approx_delta_self _ 0) (approx_delta_self _ 0) (mul_le_of_le_one_right' (mul_le_one' hy hy))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have twice_combined_width_bound : Approx3 w δ (x * x + b * b) ((x * δ x + x * δ x) + (b * δ b + b * δ b)) (w 2) :=
    approx_add ap (exists_derivation x hx) (exists_derivation b hb) (e1 _ (by rw [w.map_mul]; exact mul_le_one' hx hx))
      (e1 _ (by rw [w.map_mul]; exact mul_le_one' hb hb))
  have combined_cost_le_second_height := approx_mul ap d2 twice_combined_width_bound (r := w 2 * μ)
    (mul_le_mul_right ((mul_le_mul' hXB2 (hSqSum2.trans (mu_sq_le_one hε hμ))).trans (mul_one μ).le) _)
    (by rw [mul_comm]; exact mul_le_mul_right hXB2 _)
    (by rw [mul_comm]; exact mul_le_mul_right (hSqSum2.trans f2) _)
  have derivation_six_eq_zero := approx_mul ap d1 combined_cost_le_second_height (r := w 2 * μ ^ 2)
    (mul_le_mul_right (by rw [← w.map_mul]; exact modifiedWeights) _)
    ((mul_le_mul_left hxb _).trans (by rw [sq, mul_left_comm]))
    (by rw [mul_comm]; exact mul_le_mul_right bQ _)
  exact approx_congr derivation_six_eq_zero ex.symm (by ring)
end bounds2

theorem delta_one_le_two (ap : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have a := ap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, Valuation.map_one] at a
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at a

section core
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem quadratic_relation_delta_bound (ap : IsApproximateDerivation2 2 w δ) (hPow20 : (2 : F) ≠ 0)
    {b P P' hCofWeight cofOther : F} (hb : w b ≤ 1)
    (modifiedWeights : w P ≤ μ ^ 2) (hSumBlock : w P' ≤ μ ^ 2) (hP : Approx3 w δ P hCofWeight (w 2 * μ ^ 2))
    (hP' : Approx3 w δ P' cofOther (w 2 * μ ^ 2)) (key : (P - P') * (P - P') + 2 * ((P - P' - 1) * P' + P * b ^ 4) = 0) :
    w ((P - P') * (hCofWeight - cofOther) + ((P - P' - 1) * cofOther + P' * ((hCofWeight - cofOther) - δ 1) +
        (P * (4 * b ^ 3 * δ b) + b ^ 4 * hCofWeight)) +
      ((P - P' - 1) * P' + P * b ^ 4)) ≤ w 2 * μ ^ 2 := by
  have one := mu_sq_le_one hε hμ
  have e1 : ∀ {y : F}, w y ≤ μ ^ 2 → w 2 * w y ≤ w 2 * μ ^ 2 := fun h => mul_le_mul_right h _
  have hTwoMu : w 2 * μ ^ 2 ≤ w 2 := mul_le_of_le_one_right' one
  have standardPencil : Approx3 w δ (P - P') (hCofWeight - cofOther) (w 2 * μ ^ 2) :=
      approx_sub ap hP hP' (e1 modifiedWeights) (e1 hSumBlock)
  have le_factorial_bound : w (P - P') ≤ μ ^ 2 := (w.map_sub _ _).trans (max_le modifiedWeights hSumBlock)
  have hProjDet : Approx3 w δ (P - P' - 1) ((hCofWeight - cofOther) - δ 1) (w 2) :=
    approx_sub ap (approx_mono4 standardPencil hTwoMu) (approx_delta_self 1 _) (mul_le_of_le_one_right' (le_factorial_bound.trans one))
      (by rw [Valuation.map_one, mul_one])
  have hLeOne5 : w (P - P' - 1) ≤ 1 := (w.map_sub _ _).trans (max_le (le_factorial_bound.trans one) w.map_one.le)
  have dA : Approx3 w δ ((P - P' - 1) * P') ((P - P' - 1) * cofOther + P' * ((hCofWeight - cofOther) - δ 1)) (w 2 * μ ^ 2) :=
    approx_mul ap hProjDet hP' (mul_le_mul_right ((mul_le_of_le_one_left' hLeOne5).trans hSumBlock) _)
      (mul_le_of_le_one_left' hLeOne5) (by rw [mul_comm]; exact e1 hSumBlock)
  have exists_derivation : Approx3 w δ (b * b) (b * δ b + b * δ b) (w 2) :=
    approx_mul ap (approx_delta_self _ 0) (approx_delta_self _ 0) (mul_le_of_le_one_right' (mul_le_one' hb hb))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have scaleK : w (b * b) ≤ 1 := by rw [w.map_mul]; exact mul_le_one' hb hb
  have hFrame6 := approx_mul ap exists_derivation exists_derivation (mul_le_of_le_one_right' (mul_le_one' scaleK scaleK))
    (mul_le_of_le_one_left' scaleK) (mul_le_of_le_one_left' scaleK)
  have twice_combined_width_bound : Approx3 w δ (b ^ 4) (4 * b ^ 3 * δ b) (w 2) := approx_congr hFrame6 (by ring) (by ring)
  have hBFour2 : w (b ^ 4) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hb 4
  have hMAux : Approx3 w δ (P * b ^ 4) (P * (4 * b ^ 3 * δ b) + b ^ 4 * hCofWeight) (w 2 * μ ^ 2) :=
    approx_mul ap hP twice_combined_width_bound (mul_le_mul_right ((mul_le_of_le_one_right' hBFour2).trans modifiedWeights) _)
      (by rw [mul_comm]; exact e1 modifiedWeights) (mul_le_of_le_one_left' hBFour2)
  have lower_bound_ack_iterate : w ((P - P' - 1) * P') ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_left' hLeOne5).trans hSumBlock
  have hBoundA : w (P * b ^ 4) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hBFour2).trans modifiedWeights
  have hApprox12 := approx_add ap dA hMAux (e1 lower_bound_ack_iterate) (e1 hBoundA)
  have bG : w ((P - P' - 1) * P' + P * b ^ 4) ≤ μ ^ 2 := (w.map_add _ _).trans (max_le lower_bound_ack_iterate hBoundA)
  have hSqEq3 : (P - P') * (P - P') = -(2 * ((P - P' - 1) * P' + P * b ^ 4)) := by linear_combination key
  have hValSq : w ((P - P') * (P - P')) = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := by
    rw [hSqEq3, Valuation.map_neg, w.map_mul]
  have hProjSq : Approx3 w δ ((P - P') * (P - P')) ((P - P') * δ (P - P') + (P - P') * δ (P - P'))
      (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) :=
    approx_mul ap (approx_delta_self _ 0) (approx_delta_self _ 0) (by rw [← w.map_mul, hValSq])
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have d2 : Approx3 w δ 2 2 (w 2 * w 2) := by have := ap.prime; rw [Nat.cast_ofNat] at this; exact this
  have hCore10 := approx_mul ap d2 (approx_delta_self ((P - P' - 1) * P' + P * b ^ 4) 0)
    (r := w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) le_rfl
    (by rw [mul_zero]; exact zero_le') (le_of_eq (by rw [mul_comm, mul_assoc]))
  have digitVectorSum := approx_add ap hProjSq hCore10 (le_of_eq (by rw [hValSq])) (le_of_eq (by rw [w.map_mul]))
  unfold Approx3 at digitVectorSum
  rw [key, delta_zero5 ap, zero_sub, Valuation.map_neg] at digitVectorSum
  have hc : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hPow20
  have hY : w ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) ≤
      w 2 * μ ^ 2 := by
    have e : (P - P') * δ (P - P') + (P - P') * δ (P - P') +
        (2 * δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4) * 2) =
        2 * ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) := by ring
    rw [e, w.map_mul] at digitVectorSum
    calc _ = (w 2)⁻¹ * (w 2 * _) := (inv_mul_cancel_left₀ hc _).symm
      _ ≤ (w 2)⁻¹ * (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) := mul_le_mul_right digitVectorSum _
      _ = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := inv_mul_cancel_left₀ hc _
      _ ≤ w 2 * μ ^ 2 := e1 bG
  have e : (P - P') * (hCofWeight - cofOther) + ((P - P' - 1) * cofOther + P' * ((hCofWeight - cofOther) -
      δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * hCofWeight)) +
      ((P - P' - 1) * P' + P * b ^ 4) =
      ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) -
      (P - P') * (δ (P - P') - (hCofWeight - cofOther)) -
      (δ ((P - P' - 1) * P' + P * b ^ 4) - ((P - P' - 1) * cofOther + P' * ((hCofWeight - cofOther) - δ 1) +
          (P * (4 * b ^ 3 * δ b) + b ^ 4 * hCofWeight))) := by
    ring
  rw [e]
  refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le hY ?_)) hApprox12)
  rw [w.map_mul]; exact (mul_le_of_le_one_left' (le_factorial_bound.trans one)).trans standardPencil
end core

theorem dyadic_scale_pow_eq_half_pow (q : ℝ) (n m : ℕ) (h : q * n = m) : ArithmeticCore.GaussNorm.twoPowNeg q ^ n = (1 / 2) ^ m := by
  rw [ArithmeticCore.GaussNorm.twoPowNeg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem dyadic_scale_pos2 (q : ℝ) : 0 < ArithmeticCore.GaussNorm.twoPowNeg q := Real.rpow_pos_of_pos two_pos _

section star
open ArithmeticCore.GaussNorm ArithmeticCore.GaussNorm.StdModularFamily
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem octic_delta_error_bound (ap : IsApproximateDerivation2 2 w δ) (hPow20 : (2 : F) ≠ 0) {μ : Γ} (hε :
    w 2 ≤ μ ^ 2) (hμ : μ ≤ 1) {a : Fin 4 → F}
    (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (one : a 3 = 1) (ne : ∀ i, a i ≠ 0) (le : ∀ i, w (a i) ≤ 1)
    (h1 : w (secondMinusOne a) ≤ μ) (hFirst : w (diffZeroOne a) ≤ μ) : w (quarticRelation a ^ 2 / 2 -
        auxiliaryExpression δ a) ≤ w 2 * μ ^ 2 := by
  have hProduct4 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by rw [one] at eq; simpa using eq
  obtain ⟨modifiedWeights, hCofWeight⟩ := fourth_pow_sub_bound_and_approx hε hμ ap (le 0) (le 1) hFirst
  obtain ⟨hSumBlock, cofOther⟩ := fourth_pow_sub_bound_and_approx hε hμ ap (le 2) w.map_one.le h1
  have core := quadratic_relation_delta_bound hε hμ ap hPow20 (le 1) modifiedWeights hSumBlock hCofWeight cofOther
      (by linear_combination hProduct4)
  have hh' : auxiliaryExpression δ a = 4 * (a 0 ^ 7 * δ (a 0) + 1 ^ 7 * δ 1 - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
    have n0 := ne 0; have n1 := ne 1; have hFirstBound4 := ne 2
    simp only [StdModularFamily.auxiliaryExpression, StdModularFamily.f670928, one]
    field_simp
  have hTwoInv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ hPow20
  set P := a 0 ^ 4 - a 1 ^ 4
  set P' := a 2 ^ 4 - 1 ^ 4
  have e : quarticRelation a ^ 2 / 2 - auxiliaryExpression δ a = -(((P - P') * ((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) -
      (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) + ((P - P' - 1) * (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1) +
      P' * (((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) - (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) - δ 1) +
      (P * (4 * a 1 ^ 3 * δ (a 1)) + a 1 ^ 4 * (4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)))) +
      ((P - P' - 1) * P' + P * a 1 ^ 4)) - 3 * δ 1 * P') := by
    rw [hh', quarticRelation]
    simp only [P, P']
    linear_combination (2 : F)⁻¹ * hProduct4 - ((a 0 ^ 4 - a 1 ^ 4 - (a 2 ^ 4 - 1 ^ 4) - 1) * (a 2 ^ 4 - 1 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4) * hTwoInv
  rw [e, Valuation.map_neg]
  refine (w.map_sub _ _).trans (max_le core ?_)
  have hMul7 : w (3 : F) ≤ 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]
    exact (w.map_add _ _).trans (max_le w.map_one.le ((hε.trans (mu_sq_le_one hε hμ))))
  rw [w.map_mul, w.map_mul]
  calc w 3 * w (δ 1) * w P' ≤ 1 * w 2 * μ ^ 2 := mul_le_mul' (mul_le_mul' hMul7 (delta_one_le_two ap)) hSumBlock
    _ = w 2 * μ ^ 2 := by rw [one_mul]

theorem gauss_octic_delta_error_bound {D : Derivation K F F} {a : Fin 4 → F} {la : K} (S :
    DirectionalValuationSystem 2 K F D) (hw : S.projectedUnitValuation ∈ gaussValuations K (a 1))
    (hs : BaseHypotheses D a la) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (hμ : twoPowNeg (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (secondMinusOne a) μ) (hFirst : Le K (a 1) (diffZeroOne a) μ)
    (c : K) (hc : μ ≤ ‖c‖) :
    S.projectedUnitValuation (quarticRelation a ^ 2 / 2 - auxiliaryExpression S.δ0 a) ≤ S.projectedUnitValuation (ι (2 * c ^ 2)) := by
  have nm := hw.1
  have alpha_add_three_le_two_pow_I_two : ι 2 = (2 : F) := map_ofNat ι 2
  have hPow20 : (2 : F) ≠ 0 := by
    rw [← alpha_add_three_le_two_pow_I_two]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have le : ∀ i, S.projectedUnitValuation (a i) ≤ 1 := fun i => by
    have := (hs.le i i).1 _ hw 1 (by rw [norm_one])
    rwa [map_one, Valuation.map_one] at this
  have routing_cost_le_q_mul_overflow : (1 / 2 : ℝ) ≤ μ ^ 4 := by
    have := pow_le_pow_left₀ (dyadic_scale_pos2 _).le hμ 4
    rwa [dyadic_scale_pow_eq_half_pow _ 4 1 (by norm_num), pow_one] at this
  have m0 : 0 ≤ μ := (dyadic_scale_pos2 _).le.trans hμ
  rcases le_or_gt ‖c‖ 1 with c1 | c1
  ·
    have hBaseLe9 : S.projectedUnitValuation (ι c) ≤ 1 := by
      have := (nm c 1).2 (by rw [norm_one]; exact c1); rwa [map_one, Valuation.map_one] at this
    have hBaseTwo : S.projectedUnitValuation 2 ≤ S.projectedUnitValuation (ι c) ^ 2 := by
      rw [← alpha_add_three_le_two_pow_I_two, ← Valuation.map_pow, ← map_pow]
      refine (nm 2 (c ^ 2)).2 ?_
      rw [h2, norm_pow]
      have : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) c1 (by norm_num)
      have : μ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ m0 hc 4
      linarith
    have := octic_delta_error_bound S.alpha_grade_zero_projection hPow20 hBaseTwo hBaseLe9 hs.presentedSubmodule.eq
        hs.one hs.presentedSubmodule.ne le (h1 _ hw c hc) (hFirst _ hw c hc)
    rwa [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow, alpha_add_three_le_two_pow_I_two]
  ·
    have hTwoLe12 : S.projectedUnitValuation 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← alpha_add_three_le_two_pow_I_two]
      have := (nm 2 1).2 (by rw [h2, norm_one]; norm_num)
      rwa [map_one, Valuation.map_one] at this
    have s1 : S.projectedUnitValuation (secondMinusOne a) ≤ 1 := (S.projectedUnitValuation.map_sub _ _).trans
        (max_le (le 2) S.projectedUnitValuation.map_one.le)
    have s1' : S.projectedUnitValuation (diffZeroOne a) ≤ 1 := (S.projectedUnitValuation.map_sub _ _).trans (max_le (le 0) (le 1))
    have := octic_delta_error_bound S.alpha_grade_zero_projection hPow20 hTwoLe12 le_rfl hs.presentedSubmodule.eq
        hs.one hs.presentedSubmodule.ne le s1 s1'
    refine this.trans ?_
    rw [one_pow, mul_one, map_mul, Valuation.map_mul, alpha_add_three_le_two_pow_I_two]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow, Valuation.map_pow]
    refine one_le_pow_of_one_le' ?_ 2
    have := (nm 1 c).2 (by rw [norm_one]; exact c1.le)
    rwa [map_one, Valuation.map_one] at this
end star

section auxiliaryBlockCompatibility
open ArithmeticCore.GaussNorm ArithmeticCore.GaussNorm.StdModularFamily
variable {K : Type} [NormedField K] [Algebra K F]

theorem minor_three_expansion (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    StdModularFamily.m768693 D δ a 3 = 4 * a 3 * (-D (a 0) * δ (a 1) * a 2 + D (a 0) * δ (a 2) * a 1 + D (a 1) * δ (a 0) * a 2 -
      D (a 1) * δ (a 2) * a 0 - D (a 2) * δ (a 0) * a 1 + D (a 2) * δ (a 1) * a 0) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2
  show a 0 * a 1 * a 2 * a 3 * (4 * StdModularFamily.logDerivDifferenceDet D δ a 0 2 1 2) = _
  simp only [StdModularFamily.logDerivDifferenceDet, StdModularFamily.f670928, StdModularFamily.logDeriv5]
  field_simp
  ring

theorem minor_one_expansion (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    StdModularFamily.m768693 D δ a 1 = -4 * a 1 * (-D (a 0) * δ (a 2) * a 3 + D (a 0) * δ (a 3) * a 2 + D (a 2) * δ (a 0) * a 3 -
      D (a 2) * δ (a 3) * a 0 - D (a 3) * δ (a 0) * a 2 + D (a 3) * δ (a 2) * a 0) := by
  have h0 := n 0; have h2 := n 2; have h3 := n 3
  show a 0 * a 1 * a 2 * a 3 * (4 * StdModularFamily.logDerivDifferenceDet D δ a 2 3 0 3) = _
  simp only [StdModularFamily.logDerivDifferenceDet, StdModularFamily.f670928, StdModularFamily.logDeriv5]
  field_simp
  ring

theorem log_height_eq_four_mul_weighted_sum (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    StdModularFamily.auxiliaryExpression δ a = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  simp only [StdModularFamily.auxiliaryExpression, StdModularFamily.f670928]
  field_simp

theorem octic_delta_mul_bracket_eq_minors {D : Derivation K F F} {a : Fin 4 →
    F} (hs : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a) (δ : F → F) :
    StdModularFamily.auxiliaryExpression δ a * derivativeBracket D a 2 0 = a 1 ^ 7 * StdModularFamily.m768693 D δ a 3 /
        a 3 - a 3 ^ 7 * StdModularFamily.m768693 D δ a 1 / a 1 := by
  have n := hs.ne
  have h1 := n 1; have h3 := n 3
  by_cases c2 : (2 : F) = 0
  · have slotLabels : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [minor_three_expansion D δ n, minor_one_expansion D δ    n, log_height_eq_four_mul_weighted_sum δ n, slotLabels]; simp
  have eq_of_dim_le := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at eq_of_dim_le
  have hC8Le : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  have S : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ hC8Le; linear_combination eq_of_dim_le
  rw [div_sub_div _ _ h3 h1, eq_div_iff (mul_ne_zero h3 h1), minor_three_expansion D δ n, minor_one_expansion D δ n,
      log_height_eq_four_mul_weighted_sum δ n, derivativeBracket]
  linear_combination (4 * a 1 * a 3 * (D (a 0) * δ (a 2) - D (a 2) * δ (a 0))) * hs.eq +
    (4 * a 1 * a 3 * (δ (a 0) * a 2 - δ (a 2) * a 0)) * S
end auxiliaryBlockCompatibility

section blockDetProduct
open ArithmeticCore.GaussNorm ArithmeticCore.GaussNorm.StdModularFamily
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem minor_eq_bracket_sum (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) (i : Fin 4) :
    StdModularFamily.m768693 D δ a i = 4 * a i * ![
      δ (a 1) * derivativeBracket D a 2 3 + δ (a 2) * derivativeBracket D a 3 1 + δ (a 3) * derivativeBracket D a 1 2,
      δ (a 0) * derivativeBracket D a 2 3 + δ (a 2) * derivativeBracket D a 3 0 + δ (a 3) * derivativeBracket D a 0 2,
      δ (a 0) * derivativeBracket D a 3 1 + δ (a 1) * derivativeBracket D a 0 3 + δ (a 3) * derivativeBracket D a 1 0,
      δ (a 0) * derivativeBracket D a 2 1 + δ (a 1) * derivativeBracket D a 0 2 + δ (a 2) * derivativeBracket D a 1 0] i := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  fin_cases i
  · show a 0 * a 1 * a 2 * a 3 * (4 * StdModularFamily.logDerivDifferenceDet D δ a 2 3 1 3) = _
    simp only [StdModularFamily.logDerivDifferenceDet, StdModularFamily.f670928, StdModularFamily.logDeriv5,
        derivativeBracket]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * StdModularFamily.logDerivDifferenceDet D δ a 2 3 0 3) = _
    simp only [StdModularFamily.logDerivDifferenceDet, StdModularFamily.f670928, StdModularFamily.logDeriv5,
        derivativeBracket]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * StdModularFamily.logDerivDifferenceDet D δ a 0 1 1 3) = _
    simp only [StdModularFamily.logDerivDifferenceDet, StdModularFamily.f670928, StdModularFamily.logDeriv5,
        derivativeBracket]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * StdModularFamily.logDerivDifferenceDet D δ a 0 2 1 2) = _
    simp only [StdModularFamily.logDerivDifferenceDet, StdModularFamily.f670928, StdModularFamily.logDeriv5,
        derivativeBracket]; field_simp; simp; ring

theorem scaled_three_products_bound {x e1 e2 e3 p1 p2 hStep16 : F} {r s : Γ} (hx : w x ≤ 1) (h1 : w e1 ≤ r) (h2 :
    w e2 ≤ r) (h3 : w e3 ≤ r)
    (hFirstProduct : w p1 ≤ s) (hSecondProduct : w p2 ≤ s) (hDeltaLe4 : w hStep16 ≤ s) :
    w (4 * x * (e1 * p1 + e2 * p2 + e3 * hStep16)) ≤ w 4 * (r * s) := by
  have t : ∀ {e p : F}, w e ≤ r → w p ≤ s → w (e * p) ≤ r * s := fun he hp => by
    rw [w.map_mul]; exact mul_le_mul' he hp
  rw [w.map_mul, w.map_mul]
  refine mul_le_mul' (mul_le_of_le_one_right' hx) ?_
  exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (t h1 hFirstProduct) (t h2 hSecondProduct))) (t h3 hDeltaLe4))

theorem deriv_eighth_pow_relation {D : Derivation K F F} {a : Fin 4 → F} (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (c2 : (2 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have eq_of_dim_le := congrArg D eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at eq_of_dim_le
  have hC8Le : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  apply mul_left_cancel₀ hC8Le; linear_combination eq_of_dim_le

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem gauss_coord_le_one (S : DirectionalValuationSystem 2 K F D) (hw : S.projectedUnitValuation ∈
    gaussValuations K (a 1)) (hs : BaseHypotheses D a la) (i : Fin 4) :
    S.projectedUnitValuation (a i) ≤ 1 := by
  have := (hs.le i i).1 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem digit_linear_combo_eq_mul_transpose (hs : BaseHypotheses D a la) (i j : Fin 4) : derivativeBracket D a i j =
    ι la * normalizedDigitCombo D a la j i := by
  have : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  rw [normalizedDigitCombo]; field_simp

theorem gauss_bracket_le_scale (S : DirectionalValuationSystem 2 K F D) (hw : S.projectedUnitValuation ∈
    gaussValuations K (a 1)) (hs : BaseHypotheses D a la) (i j : Fin 4) :
    S.projectedUnitValuation (derivativeBracket D a i j) ≤ S.projectedUnitValuation (ι la) := by
  rw [digit_linear_combo_eq_mul_transpose hs, S.projectedUnitValuation.map_mul]
  refine mul_le_of_le_one_right' ?_
  have := (hs.le j i).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem octic_delta_variation_le_eight (S : DirectionalValuationSystem 2 K F D) (hw : S.projectedUnitValuation ∈
    gaussValuations K (a 1)) (hs : BaseHypotheses D a la) (d : S.Dir) :
    S.projectedUnitValuation (StdModularFamily.auxiliaryExpression (S.δ d) a -
        StdModularFamily.auxiliaryExpression S.δ0 a) ≤ S.projectedUnitValuation (ι 8) := by
  have n := hs.presentedSubmodule.ne
  rw [log_height_eq_four_mul_weighted_sum _ n, log_height_eq_four_mul_weighted_sum _ n, map_ofNat]
  by_cases c2 : (2 : F) = 0
  · have slotLabels : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [slotLabels]; simp
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have isBoundedDatum := deriv_eighth_pow_relation (D := D) hs.presentedSubmodule.eq c2
  set E : Fin 4 → F := fun k => S.δ d (a k) - S.δ0 (a k) - φ * D (a k)
  have e : 4 * (a 0 ^ 7 * S.δ d (a 0) + a 3 ^ 7 * S.δ d (a 3) - a 1 ^ 7 * S.δ d (a 1) - a 2 ^ 7 * S.δ d (a 2)) -
      4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) - a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) =
      4 * (a 0 ^ 7 * E 0 + a 3 ^ 7 * E 3 - a 1 ^ 7 * E 1 - a 2 ^ 7 * E 2) := by
    simp only [E]; linear_combination (4 * φ) * isBoundedDatum
  rw [e]
  have le := gauss_coord_le_one S hw hs
  have t : ∀ k, S.projectedUnitValuation (a k ^ 7 * E k) ≤ S.projectedUnitValuation 2 := fun k => by
    rw [S.projectedUnitValuation.map_mul, Valuation.map_pow]
    calc S.projectedUnitValuation (a k) ^ 7 * S.projectedUnitValuation (E k) ≤ 1 * S.projectedUnitValuation 2 :=
          mul_le_mul' (pow_le_one' (le k) 7) ((hφ _).trans (mul_le_of_le_one_right' (le k)))
      _ = S.projectedUnitValuation 2 := one_mul _
  rw [show (8 : F) = 4 * 2 by norm_num, S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_mul]
  refine mul_le_mul_right ?_ _
  exact (S.projectedUnitValuation.map_sub _ _).trans (max_le ((S.projectedUnitValuation.map_sub _ _).trans
      (max_le ((S.projectedUnitValuation.map_add _ _).trans
    (max_le (t 0) (t 3))) (t 1))) (t 2))

theorem minor_variation_le_eight_mul_scale (S : DirectionalValuationSystem 2 K F D) (hw : S.projectedUnitValuation ∈
    gaussValuations K (a 1)) (hs : BaseHypotheses D a la) (d : S.Dir) (i : Fin 4) :
    S.projectedUnitValuation (StdModularFamily.m768693 D (S.δ d) a i - StdModularFamily.m768693 D S.δ0 a i) ≤
        S.projectedUnitValuation (ι (8 * la)) := by
  have n := hs.presentedSubmodule.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have le := gauss_coord_le_one S hw hs
  have hE : ∀ k, S.projectedUnitValuation (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.projectedUnitValuation 2 := fun k =>
    (hφ _).trans (mul_le_of_le_one_right' (le k))
  have P := gauss_bracket_le_scale S hw hs
  rw [minor_eq_bracket_sum D _ n, minor_eq_bracket_sum D _ n, map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num,
      S.projectedUnitValuation.map_mul,
    S.projectedUnitValuation.map_mul]
  fin_cases i
  · have e : 4 * a 0 * (S.δ d (a 1) * derivativeBracket D a 2 3 + S.δ d (a 2) * derivativeBracket D a 3 1 +
      S.δ d (a 3) * derivativeBracket D a 1 2) -
        4 * a 0 * (S.δ0 (a 1) * derivativeBracket D a 2 3 + S.δ0 (a 2) * derivativeBracket D a 3 1 + S.δ0 (a 3) *
            derivativeBracket D a 1 2) =
        4 * a 0 * ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * derivativeBracket D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * derivativeBracket D a 3 1 + (S.δ d (a 3) - S.δ0 (a 3) -
              φ * D (a 3)) * derivativeBracket D a 1 2) := by
      simp only [derivativeBracket]; ring
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [e]
    exact (scaled_three_products_bound (le 0) (hE 1) (hE 2) (hE 3) (P 2 3) (P 3 1) (P 1 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 1 * (S.δ d (a 0) * derivativeBracket D a 2 3 + S.δ d (a 2) * derivativeBracket D a 3 0 +
      S.δ d (a 3) * derivativeBracket D a 0 2) -
        4 * a 1 * (S.δ0 (a 0) * derivativeBracket D a 2 3 + S.δ0 (a 2) * derivativeBracket D a 3 0 + S.δ0 (a 3) *
            derivativeBracket D a 0 2) =
        4 * a 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * derivativeBracket D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * derivativeBracket D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) -
              φ * D (a 3)) * derivativeBracket D a 0 2) := by
      simp only [derivativeBracket]; ring
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; rw [e]
    exact (scaled_three_products_bound (le 1) (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 2 * (S.δ d (a 0) * derivativeBracket D a 3 1 + S.δ d (a 1) * derivativeBracket D a 0 3 +
      S.δ d (a 3) * derivativeBracket D a 1 0) -
        4 * a 2 * (S.δ0 (a 0) * derivativeBracket D a 3 1 + S.δ0 (a 1) * derivativeBracket D a 0 3 + S.δ0 (a 3) *
            derivativeBracket D a 1 0) =
        4 * a 2 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * derivativeBracket D a 3 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * derivativeBracket D a 0 3 + (S.δ d (a 3) - S.δ0 (a 3) -
              φ * D (a 3)) * derivativeBracket D a 1 0) := by
      simp only [derivativeBracket]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (scaled_three_products_bound (le 2) (hE 0) (hE 1) (hE 3) (P 3 1) (P 0 3) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 3 * (S.δ d (a 0) * derivativeBracket D a 2 1 + S.δ d (a 1) * derivativeBracket D a 0 2 +
      S.δ d (a 2) * derivativeBracket D a 1 0) -
        4 * a 3 * (S.δ0 (a 0) * derivativeBracket D a 2 1 + S.δ0 (a 1) * derivativeBracket D a 0 2 + S.δ0 (a 2) *
            derivativeBracket D a 1 0) =
        4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * derivativeBracket D a 2 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * derivativeBracket D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) -
              φ * D (a 2)) * derivativeBracket D a 1 0) := by
      simp only [derivativeBracket]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (scaled_three_products_bound (le 3) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
end blockDetProduct

section ring
open ArithmeticCore.GaussNorm ArithmeticCore.GaussNorm.StdModularFamily ArithmeticCore.PadicCubicGrowth
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem minor_and_octic_delta_mem (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R)
    (ha : ∀ i, a i ∈ R ∧ (a i)⁻¹ ∈ R) (i : Fin 4) : StdModularFamily.m768693 D δ a i ∈ R ∧
        StdModularFamily.auxiliaryExpression δ a ∈ R := by
  have hep : ∀ i, StdModularFamily.f670928 δ a i ∈ R := fun i => by
    rw [StdModularFamily.f670928, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).2 (ha i).2
  have hdl : ∀ i, StdModularFamily.logDeriv5 D a i ∈ R := fun i => by
    rw [StdModularFamily.logDeriv5, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).1 (ha i).2
  have hb : ∀ i j k l, StdModularFamily.logDerivDifferenceDet D δ a i j k l ∈ R := fun i j k l =>
    R.sub_mem (R.mul_mem (R.sub_mem (hep i) (hep j)) (R.sub_mem (hdl k) (hdl l)))
      (R.mul_mem (R.sub_mem (hep k) (hep l)) (R.sub_mem (hdl i) (hdl j)))
  have h4 : (4 : F) ∈ R := by have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this
  have hX : a 0 * a 1 * a 2 * a 3 ∈ R :=
    R.mul_mem (R.mul_mem (R.mul_mem (ha 0).1 (ha 1).1) (ha 2).1) (ha 3).1
  refine ⟨R.mul_mem hX (R.mul_mem h4 ?_), ?_⟩
  · fin_cases i
    · exact hb 2 3 1 3
    · exact hb 2 3 0 3
    · exact hb 0 1 1 3
    · exact hb 0 2 1 2
  · have t : ∀ k, a k ^ 8 * StdModularFamily.f670928 δ a k ∈ R := fun k => R.mul_mem (R.pow_mem (ha k).1 8) (hep k)
    exact R.mul_mem h4 (R.sub_mem (R.sub_mem (R.add_mem (t 0) (t 3)) (t 1)) (t 2))

theorem gaErr (h : BaseHypotheses D a la) (i : Fin 4) : a i ∈ degreeBounded K (a 1) 1 := fun u hu => by
  have := h.badPrimes u hu 3 1 (by decide)
  rw [h.one, Valuation.map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)

theorem normalized_bracket_mem_degree_two (h : BaseHypotheses D a la) (i j : Fin 4) : normalizedDigitCombo D a la i j ∈
    degreeBounded K (a 1) 2 := degreeBounded.div_const2 (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.presentedSubmodule.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using gaErr h i u hu
  have e : derivativeBracket D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [derivativeBracket, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la

theorem minor_pair_cubic_place_bound (hs : BaseHypotheses D a la) (δ : F → F) (u : Valuation F Γ) (hu :
    IsGeometricValuation K u) (hδ : ∀ g, u (δ g) ≤ u g) :
    u (StdModularFamily.m768693 D δ a 3) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 ∧
      u (StdModularFamily.m768693 D δ a 1 / a 1) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
  have n := hs.presentedSubmodule.ne
  have ua : ∀ k, u (a k) ≤ max 1 (u (a 1)) := fun k => by simpa using gaErr hs k u hu
  have decomposition_error_change_le : ∀ k, u (δ (a k)) ≤ max 1 (u (a 1)) := fun k => (hδ _).trans (ua k)
  have up : ∀ i j, u (derivativeBracket D a i j) ≤ u (ι la) * max 1 (u (a 1)) ^ 2 := fun i j => by
    rw [digit_linear_combo_eq_mul_transpose hs, u.map_mul]; exact mul_le_mul_right (normalized_bracket_mem_degree_two hs j i u hu) _
  have u4 : u 4 ≤ 1 := by
    have := degreeBounded.c (K := K) (t := a 1) (4 : K) u hu; rwa [map_ofNat, pow_zero] at this
  have fin : u 4 * (max 1 (u (a 1)) * (u (ι la) * max 1 (u (a 1)) ^ 2)) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
    refine (mul_le_of_le_one_left' u4).trans (le_of_eq ?_)
    rw [mul_left_comm, ← pow_succ']
  constructor
  · have hBound2_2 : StdModularFamily.m768693 D δ a 3 = 4 * a 3 * (δ (a 0) * derivativeBracket D a 2 1 +
      δ (a 1) * derivativeBracket D a 0 2 + δ (a 2) * derivativeBracket D a 1 0) :=
      minor_eq_bracket_sum D δ n 3
    rw [hBound2_2]
    refine (scaled_three_products_bound (by rw [hs.one, u.map_one]) (decomposition_error_change_le 0)
        (decomposition_error_change_le 1) (decomposition_error_change_le 2) (up 2 1) (up 0 2) (up 1 0)).trans fin
  · have m1 : StdModularFamily.m768693 D δ a 1 = 4 * a 1 * (δ (a 0) * derivativeBracket D a 2 3 + δ (a 2) *
      derivativeBracket D a 3 0 + δ (a 3) * derivativeBracket D a 0 2) :=
      minor_eq_bracket_sum D δ n 1
    have e : StdModularFamily.m768693 D δ a 1 / a 1 = 4 * 1 * (δ (a 0) * derivativeBracket D a 2 3 + δ (a 2) *
        derivativeBracket D a 3 0 + δ (a 3) * derivativeBracket D a 0 2) := by
      rw [m1, eq_comm, eq_div_iff (n 1)]; ring
    rw [e]
    exact (scaled_three_products_bound u.map_one.le (decomposition_error_change_le 0) (decomposition_error_change_le 2)
        (decomposition_error_change_le 3) (up 2 3) (up 3 0) (up 0 2)).trans fin
end ring

section lastc
open ArithmeticCore.GaussNorm ArithmeticCore.GaussNorm.StdModularFamily
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem valuation_lt_of_norm_lt {w : Valuation F Γ} (nm : isNormCompatible K w) {c c' : K} (h : ‖c‖ < ‖c'‖) : w (ι c) < w (ι c') :=
  (lt_iff_lt_of_le_iff_le (nm c' c)).2 h

theorem exists_const_bound_of_le [IsAlgClosed K] (S : DirectionalValuationSystem 2 K F D) (hw :
    S.projectedUnitValuation ∈ gaussValuations K (a 1)) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (m0 : 0 ≤ μ) {g : F} (hg : Le K (a 1) g μ) : ∃ c : K, S.projectedUnitValuation g ≤
        S.projectedUnitValuation (ι c) ∧ ‖c‖ ≤ μ := by
  obtain ⟨c, hc⟩ := S.scale g
  refine ⟨c, hc.le, ?_⟩
  by_contra b
  rw [not_le] at b
  have c0 : 0 < ‖c‖ := m0.trans_lt b
  obtain ⟨u, u1, hLeMul3⟩ := exists_norm_ge_lt_one h2 ((div_lt_one c0).2 b)
  have := hg _ hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ c0).1 u1)
  rw [hc] at this
  have := (hw.1 _ _).1 this
  rw [norm_mul] at this
  nlinarith [norm_nonneg u]

theorem exists_max_norm_choice (c1 c2 : K) : ∃ c : K, ‖c1‖ ≤ ‖c‖ ∧ ‖c2‖ ≤ ‖c‖ ∧ (c = c1 ∨ c = c2) := by
  rcases le_total ‖c1‖ ‖c2‖ with h | h
  · exact ⟨c2, h, le_rfl, Or.inr rfl⟩
  · exact ⟨c1, le_rfl, h, Or.inl rfl⟩

theorem normalized_deriv_error_lt_one [IsAlgClosed K] (S : DirectionalValuationSystem 2 K F D) (hw :
    S.projectedUnitValuation ∈ gaussValuations K (a 1)) (hs : BaseHypotheses D a la)
    (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : twoPowNeg (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (secondMinusOne a) μ)
    (hFirst : Le K (a 1) (diffZeroOne a) μ) {κ π : K} (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) (hyPos one_le_y : F) :
    S.projectedUnitValuation ((ι κ * quarticRelation a ^ 2 * normalizedDigitCombo D a la 0 2 / 2 - a 1 ^ 7 * hyPos - one_le_y) / ι π -
      a 1 ^ 7 * ((ι κ * StdModularFamily.m768693 D S.δ0 a 3 / ι la - hyPos) / ι π) -
      (-(ι κ * StdModularFamily.m768693 D S.δ0 a 1) / (a 1 * ι la) - one_le_y) / ι π) < 1 := by
  have nm := hw.1
  have n := hs.presentedSubmodule.ne
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have m0 : 0 ≤ μ := (dyadic_scale_pos2 _).le.trans hμ
  have auxiliaryBlockCompatibility := octic_delta_mul_bracket_eq_minors hs.presentedSubmodule S.δ0
  have hProdEq15 : StdModularFamily.auxiliaryExpression S.δ0 a * normalizedDigitCombo D a la 0 2 =
      a 1 ^ 7 * StdModularFamily.m768693 D S.δ0 a 3 / ι la - StdModularFamily.m768693 D S.δ0 a 1 / (a 1 * ι la) := by
    calc StdModularFamily.auxiliaryExpression S.δ0 a * normalizedDigitCombo D a la 0 2 =
        StdModularFamily.auxiliaryExpression S.δ0 a * derivativeBracket D a 2 0 / ι la := by rw [normalizedDigitCombo,
        mul_div_assoc]
      _ = (a 1 ^ 7 * StdModularFamily.m768693 D S.δ0 a 3 / a 3 - a 3 ^ 7 * StdModularFamily.m768693 D S.δ0 a 1 /
          a 1)           / ι la := by rw [auxiliaryBlockCompatibility]
      _ = _ := by rw [hs.one]; ring
  have e : (ι κ * quarticRelation a ^ 2 * normalizedDigitCombo D a la 0 2 / 2 - a 1 ^ 7 * hyPos - one_le_y) / ι π -
      a 1 ^ 7 * ((ι κ * StdModularFamily.m768693 D S.δ0 a 3 / ι la - hyPos) / ι π) -
      (-(ι κ * StdModularFamily.m768693 D S.δ0 a 1) / (a 1 * ι la) - one_le_y) / ι π =
      ι κ * normalizedDigitCombo D a la 0 2 * (quarticRelation a ^ 2 / 2 - StdModularFamily.auxiliaryExpression S.δ0 a) / ι π := by
    linear_combination (ι κ / ι π) * hProdEq15
  rw [e]
  obtain ⟨c1, s1, n1⟩ := exists_const_bound_of_le S hw h2 m0 h1
  obtain ⟨c2, s2, hFirstBound4⟩ := exists_const_bound_of_le S hw h2 m0 hFirst
  obtain ⟨finiteness_branch_of_auxiliary_results, hc3⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 4)
  have sampleDegrees : ‖finiteness_branch_of_auxiliary_results‖ ^ 4 = 1 / 2 := by rw [← norm_pow, hc3, h2]
  obtain ⟨slotLabels, l1, routing_lower_bound, K_mul_Co_le_first_aux_constant⟩ := exists_max_norm_choice c1 c2
  obtain ⟨c, routing_index_count_le_two_pow_T, routing_cost_le_q_mul_overflow, o⟩ :=
      exists_max_norm_choice slotLabels finiteness_branch_of_auxiliary_results
  have hMuAux : ‖c‖ ≤ μ := by
    rcases o with rfl | rfl
    · rcases K_mul_Co_le_first_aux_constant with rfl | rfl <;> assumption
    · have : twoPowNeg (1 / 4) = ‖c‖ := by
        refine (pow_left_inj₀ (dyadic_scale_pos2 _).le (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
        rw [dyadic_scale_pow_eq_half_pow _ 4 1 (by norm_num), sampleDegrees, pow_one]
      exact this ▸ hμ
  have hNondegAll : ‖c‖ ≤ 1 := hMuAux.trans hμ1
  have hWidthBound : S.projectedUnitValuation (ι c) ≤ 1 := by
    have := (nm c 1).2 (by rw [norm_one]; exact hNondegAll); rwa [map_one, Valuation.map_one] at this
  have alpha_add_three_le_two_pow_I_two : ι 2 = (2 : F) := map_ofNat ι 2
  have hPow20 : (2 : F) ≠ 0 := by
    rw [← alpha_add_three_le_two_pow_I_two]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have hBaseTwo : S.projectedUnitValuation 2 ≤ S.projectedUnitValuation (ι c) ^ 2 := by
    rw [← alpha_add_three_le_two_pow_I_two, ← Valuation.map_pow, ← map_pow]
    refine (nm 2 (c ^ 2)).2 ?_
    rw [h2, norm_pow, ← sampleDegrees]
    have a1 : ‖finiteness_branch_of_auxiliary_results‖ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) routing_cost_le_q_mul_overflow 4
    have a2 : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hNondegAll (by norm_num)
    linarith
  have haStep : S.projectedUnitValuation (secondMinusOne a) ≤ S.projectedUnitValuation (ι c) :=
      s1.trans ((nm _ _).2 (l1.trans routing_index_count_le_two_pow_T))
  have hbStep : S.projectedUnitValuation (diffZeroOne a) ≤ S.projectedUnitValuation (ι c) :=
      s2.trans ((nm _ _).2 (routing_lower_bound.trans routing_index_count_le_two_pow_T))
  have H := octic_delta_error_bound S.alpha_grade_zero_projection hPow20 hBaseTwo hWidthBound hs.presentedSubmodule.eq
      hs.one n (gauss_coord_le_one S hw hs) haStep hbStep
  have hFirstProduct : S.projectedUnitValuation (normalizedDigitCombo D a la 0 2) ≤ 1 := by
    have := (hs.le 0 2).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have lt : S.projectedUnitValuation (ι (κ * (2 * c ^ 2))) < S.projectedUnitValuation (ι π) := by
    refine valuation_lt_of_norm_lt nm (lt_of_le_of_lt ?_ hκ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, ← mul_assoc, mul_comm ‖κ‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hMuAux 2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((S.projectedUnitValuation.ne_zero_iff).2 hpi))]
  refine lt_of_le_of_lt ?_ lt
  rw [S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_mul, map_mul, S.projectedUnitValuation.map_mul,
      map_mul, map_pow, S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_pow,
      alpha_add_three_le_two_pow_I_two]
  exact mul_le_mul' (mul_le_of_le_one_right' hFirstProduct) H
end lastc

section BlockBounds
open ArithmeticCore.GaussNorm ArithmeticCore.GaussNorm.StdModularFamily
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem minor_pair_cubic_variation_bound (S : DirectionalValuationSystem 2 K F D) (hs : BaseHypotheses D a la)
    (W : Γ) (hW : 1 ≤ W) (ha : ∀ i, S.projectedUnitValuation (a i) ≤ W)
    (hp : ∀ i j, S.projectedUnitValuation (normalizedDigitCombo D a la i j) ≤ W ^ 2) (d : S.Dir) :
    S.projectedUnitValuation (StdModularFamily.m768693 D (S.δ d) a 3 - StdModularFamily.m768693 D S.δ0 a 3) ≤
        S.projectedUnitValuation (ι (8 * la)) * W ^ 3 ∧
      S.projectedUnitValuation (StdModularFamily.m768693 D (S.δ d) a 1 / a 1 - StdModularFamily.m768693 D S.δ0 a 1 /
          a 1) ≤ S.projectedUnitValuation (ι (8 * la)) * W ^ 3 := by
  have n := hs.presentedSubmodule.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hE : ∀ k, S.projectedUnitValuation (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.projectedUnitValuation 2 * W := fun k =>
    (hφ _).trans (mul_le_mul_right (ha k) _)
  have P : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ S.projectedUnitValuation (ι la) * W ^ 2 := fun i j => by
    rw [digit_linear_combo_eq_mul_transpose hs, S.projectedUnitValuation.map_mul]; exact mul_le_mul_right (hp j i) _
  have fin : S.projectedUnitValuation 4 * (S.projectedUnitValuation 2 * W * (S.projectedUnitValuation (ι la) * W ^ 2)) =
      S.projectedUnitValuation (ι (8 * la)) * W ^ 3 := by
    rw [map_mul ι, map_ofNat ι 8, show (8 : F) = 4 * 2 by norm_num, S.projectedUnitValuation.map_mul,
        S.projectedUnitValuation.map_mul, pow_succ' W 2]
    ac_rfl
  constructor
  · have hTermDLast : StdModularFamily.m768693 D (S.δ d) a 3 = 4 * a 3 * (S.δ d (a 0) * derivativeBracket D a 2 1 +
      S.δ d (a 1) * derivativeBracket D a 0 2 +
        S.δ d (a 2) * derivativeBracket D a 1 0) := minor_eq_bracket_sum D _ n 3
    have hTermLast : StdModularFamily.m768693 D S.δ0 a 3 = 4 * a 3 * (S.δ0 (a 0) * derivativeBracket D a 2 1 +
        S.δ0 (a 1) * derivativeBracket D a 0 2 +
        S.δ0 (a 2) * derivativeBracket D a 1 0) := minor_eq_bracket_sum D _ n 3
    have e : StdModularFamily.m768693 D (S.δ d) a 3 - StdModularFamily.m768693 D S.δ0 a 3 =
        4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * derivativeBracket D a 2 1 +
        (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * derivativeBracket D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ *
            D (a 2)) * derivativeBracket D a 1 0) := by
      rw [hTermDLast, hTermLast]; simp only [derivativeBracket]; ring
    rw [e, ← fin]
    exact scaled_three_products_bound (by rw [hs.one, Valuation.map_one]) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)
  · have hTermDOne : StdModularFamily.m768693 D (S.δ d) a 1 = 4 * a 1 * (S.δ d (a 0) * derivativeBracket D a 2 3 +
      S.δ d (a 2) * derivativeBracket D a 3 0 +
        S.δ d (a 3) * derivativeBracket D a 0 2) := minor_eq_bracket_sum D _ n 1
    have hValSum2 : StdModularFamily.m768693 D S.δ0 a 1 = 4 * a 1 * (S.δ0 (a 0) * derivativeBracket D a 2 3 +
        S.δ0 (a 2) * derivativeBracket D a 3 0 +
        S.δ0 (a 3) * derivativeBracket D a 0 2) := minor_eq_bracket_sum D _ n 1
    have e : StdModularFamily.m768693 D (S.δ d) a 1 / a 1 - StdModularFamily.m768693 D S.δ0 a 1 / a 1 =
        4 * 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * derivativeBracket D a 2 3 +
        (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * derivativeBracket D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ *
            D (a 3)) * derivativeBracket D a 0 2) := by
      rw [hTermDOne, hValSum2, ← sub_div, div_eq_iff (n 1)]; simp only [derivativeBracket]; ring
    rw [e, ← fin]
    exact scaled_three_products_bound S.projectedUnitValuation.map_one.le (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)
end BlockBounds

end ArithmeticCore.GaussNorm.OcticDerivativeEstimates
