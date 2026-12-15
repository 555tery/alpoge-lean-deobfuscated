/- Reading edition
Builds a geometric ladder of scales with ratio slightly above one, covering an interval
below L. Proves monotonicity, separation, cardinality bounds, and approximates linear and
quadratic weighted scale sums by Riemann-type integrals.
-/

module

public import P.PrimeCoordinates.L.LogarithmicWindowsAndProjectiveWeights

@[expose] public section

open scoped BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

theorem geometric_sum_log_bounds {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have low : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have high : ρ - 1 ≤ ρ * Real.log ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hρ.ne'] at this
  induction K with
  | zero => simp
  | succ K ih =>
    have pos : 0 ≤ a * ρ ^ K := by positivity
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · linarith [ih.1, mul_le_mul_of_nonneg_left low pos]
    · linarith [ih.2, mul_le_mul_of_nonneg_left high pos]

def ratio_const_of_sq_eq (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def count2 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / PrimeCoordinates.dyadicScale η⌋₊
def gridPoint2 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * ratio_const_of_sq_eq η ^ k / (1 - η / 4)
def geometricGrid (θ η L : ℝ) : Finset ℝ := (Finset.range (count2 θ η)).image (gridPoint2 θ η L)

variable {θ η L : ℝ}

theorem ratio_bounds (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) : 1 < ratio_const_of_sq_eq η ∧
    ratio_const_of_sq_eq η ≤ 1 + η ∧ η / 2 ≤ PrimeCoordinates.dyadicScale η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine ⟨(one_lt_div pos).2 (by linarith), (div_le_iff₀ pos).2 (by nlinarith), ?_⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith

theorem lo_centre (eta_le_one_div_fifty : η < 1 / 4) (k : ℕ) : PrimeCoordinates.lo η (gridPoint2 θ η L k) =
    θ * L * ratio_const_of_sq_eq η ^ k :=
  div_mul_cancel₀ _ (by linarith)

theorem upper_centre (k : ℕ) : PrimeCoordinates.upperWindow η (gridPoint2 θ η L k) = θ * L * ratio_const_of_sq_eq η ^ (k + 1) := by
  rw [PrimeCoordinates.upperWindow, gridPoint2, pow_succ, ← mul_assoc, ratio_const_of_sq_eq]
  ring

theorem centre_strict_mono (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) (hL : 0 < L) :
    StrictMono (gridPoint2 θ η L) := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (ratio_bounds hη eta_le_one_div_fifty).1 h)
    (mul_pos (by linarith) hL)) (by linarith)

theorem count_bounds (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) :
    θ * ratio_const_of_sq_eq η ^ count2 θ η ≤ 1 ∧ 1 - η ≤ θ * ratio_const_of_sq_eq η ^ count2 θ η ∧ (count2 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, w⟩ := ratio_bounds hη eta_le_one_div_fifty
  have hθ : 0 < θ := by linarith
  have hw : 0 < PrimeCoordinates.dyadicScale η := by linarith
  have hLogInvNonneg : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).2 h1.le)
  have hLogInvLeOne : Real.log θ⁻¹ ≤ 1 := by
    have : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ two_pos]; linarith
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]
  have below : (count2 θ η : ℝ) ≤ Real.log θ⁻¹ / PrimeCoordinates.dyadicScale η := Nat.floor_le (div_nonneg hLogInvNonneg hw.le)
  have above : Real.log θ⁻¹ / PrimeCoordinates.dyadicScale η < (count2 θ η + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  have power : ∀ k : ℕ, Real.log (ratio_const_of_sq_eq η ^ k) = k * PrimeCoordinates.dyadicScale η := fun k => Real.log_pow _ _
  rw [le_div_iff₀ hw] at below
  rw [div_lt_iff₀ hw, ← power, Real.log_lt_log_iff (inv_pos.2 hθ) (by positivity), inv_lt_iff_one_lt_mul₀' hθ,
    pow_succ, ← mul_assoc] at above
  have last : θ * ratio_const_of_sq_eq η ^ count2 θ η ≤ 1 := by
    rwa [← power, Real.log_le_log_iff (by positivity) (inv_pos.2 hθ), le_inv_comm₀ (by positivity) hθ,
      ← one_div, le_div_iff₀ (by positivity)] at below
  refine ⟨last, ?_, ?_⟩
  · have pos : 0 < θ * ratio_const_of_sq_eq η ^ count2 θ η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (count2 θ η))]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη eta_le_one_div_fifty hL

theorem mem_scales_bounds : ∀ l ∈ geometricGrid θ η L, L / 2 ≤ l ∧ PrimeCoordinates.upperWindow η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  have r₁ := (ratio_bounds hη eta_le_one_div_fifty).1.le
  have pos : 0 < θ * L := mul_pos (by linarith) hL
  constructor
  · rw [gridPoint2, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ r₁ (n := k)) pos.le]
  · rw [upper_centre]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r₁ (show k + 1 ≤ _ from Finset.mem_range.1 hk)) pos.le
    linarith [mul_le_mul_of_nonneg_right (count_bounds h0 h1 hη eta_le_one_div_fifty).1 hL.le]

omit h1 in
theorem scales_separated : ∀ l ∈ geometricGrid θ η L, ∀ l' ∈ geometricGrid θ η L, l < l' →
    PrimeCoordinates.upperWindow η l ≤ PrimeCoordinates.lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  rw [upper_centre, lo_centre eta_le_one_div_fifty]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ratio_bounds hη eta_le_one_div_fifty).1.le
    ((centre_strict_mono h0 hη eta_le_one_div_fifty hL).lt_iff_lt.1 h)) (mul_pos (by linarith) hL).le

omit hL in
theorem scales_card_le : ((geometricGrid θ η L).card : ℝ) ≤ 2 / η := by
  refine le_trans ?_ (count_bounds h0 h1 hη eta_le_one_div_fifty).2.2
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)

omit h1 in
theorem sum_scales_lo_eq (f : ℝ → ℝ) :
    ∑ l ∈ geometricGrid θ η L, f (PrimeCoordinates.lo η l) = ∑ k ∈ Finset.range (count2 θ η), f (θ * L * ratio_const_of_sq_eq η ^ k) := by
  rw [geometricGrid, Finset.sum_image (centre_strict_mono h0 hη eta_le_one_div_fifty hL).injective.injOn]
  simp only [lo_centre eta_le_one_div_fifty]

theorem linear_scale_sum_approx : |∑ l ∈ geometricGrid θ η L, PrimeCoordinates.lo η l * PrimeCoordinates.dyadicScale η -
    (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, w⟩ := ratio_bounds hη eta_le_one_div_fifty
  obtain ⟨c₁, c₂, -⟩ := count_bounds h0 h1 hη eta_le_one_div_fifty
  obtain ⟨s₁, s₂⟩ := geometric_sum_log_bounds (mul_pos (by linarith : 0 < θ) hL).le (one_pos.trans r₁) (count2 θ η)
  rw [sum_scales_lo_eq h0 hη eta_le_one_div_fifty hL (· * PrimeCoordinates.dyadicScale η)]
  change |∑ k ∈ _, _ * Real.log (ratio_const_of_sq_eq η) - _| ≤ _
  set S := ∑ k ∈ Finset.range (count2 θ η), θ * L * ratio_const_of_sq_eq η ^ k * Real.log (ratio_const_of_sq_eq η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.log_nonneg r₁.le)
  have d₁ := mul_le_mul_of_nonneg_right c₁ hL.le
  have d₂ := mul_le_mul_of_nonneg_right c₂ hL.le
  have d₃ := mul_le_mul_of_nonneg_right r₂ S₀
  have hEtaMulLe4 : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
  rw [abs_le]
  constructor <;> nlinarith

theorem quadratic_scale_sum_approx :
    |∑ l ∈ geometricGrid θ η L, PrimeCoordinates.lo η l ^ 2 * PrimeCoordinates.dyadicScale η - (1 - θ ^ 2) /
        2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := ratio_bounds hη eta_le_one_div_fifty
  obtain ⟨c₁, c₂, -⟩ := count_bounds h0 h1 hη eta_le_one_div_fifty
  obtain ⟨s₁, s₂⟩ := geometric_sum_log_bounds (sq_nonneg (θ * L)) (pow_pos (one_pos.trans r₁) 2) (count2 θ η)
  rw [sum_scales_lo_eq h0 hη eta_le_one_div_fifty hL (· ^ 2 * PrimeCoordinates.dyadicScale η)]
  set S := ∑ k ∈ Finset.range (count2 θ η), (θ * L * ratio_const_of_sq_eq η ^ k) ^ 2 * PrimeCoordinates.dyadicScale η
  have hGeomSum : ∑ k ∈ Finset.range (count2 θ η), (θ * L) ^ 2 * (ratio_const_of_sq_eq η ^ 2) ^ k * Real.log
      (ratio_const_of_sq_eq η ^ 2) = 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, pow_right_comm]
    change _ = 2 * (_ * Real.log (ratio_const_of_sq_eq η))
    push_cast
    ring
  have last : (θ * L) ^ 2 * (ratio_const_of_sq_eq η ^ 2) ^ count2 θ η = (θ * ratio_const_of_sq_eq η ^ count2 θ η) ^ 2 * L ^ 2 := by
    rw [pow_right_comm]
    ring
  rw [hGeomSum, last] at s₁ s₂
  set u := θ * ratio_const_of_sq_eq η ^ count2 θ η
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have d₁ : u ^ 2 * L ^ 2 ≤ 1 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₂ : (1 - 2 * η) * L ^ 2 ≤ u ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₃ : ratio_const_of_sq_eq η ^ 2 * (2 * S) ≤ (1 + 3 * η) * (2 * S) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have hEtaMulLe4 : η * (2 * S) ≤ η * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ * L)]) hη.le
  have hEtaLNonneg : 0 ≤ η * L ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
