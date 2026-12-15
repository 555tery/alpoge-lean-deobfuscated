/- Reading edition
Establishes geometric ceiling bounds and idempotence, then relates a bounded profile’s
rounding excess and deficit to its signed and squared rounding errors.
-/

module

public import P.PrimeCoordinates.B.BoundedProfilesAndIntegralRealizations
import P.Auxiliary.G.GeometricScaleRounding

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BoundedProfile
variable {p : ℕ}

theorem indicator_measurable_bddAbove (γ : BoundedProfile (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)
def on (γ : BoundedProfile (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : BoundedProfile (p := p) :=
    ⟨_, indicator_measurable_bddAbove γ hA⟩
theorem toNNReal_measurable_bddAbove : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_real_toNNReal, p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_iff_le_coe.2 hμ.2.le
protected def id2 : BoundedProfile (p := p) := ⟨_, toNNReal_measurable_bddAbove⟩
def weightLevelSet (γ : BoundedProfile (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem measurableSet_weight_level (γ : BoundedProfile (p := p)) (n : ℤ) : MeasurableSet (γ.weightLevelSet n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem one_lt_prime_cast2 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem geometricCeil_bounds_strict (ht : 0 < t) (hμ : 0 < μ) : t ≤ geometricCeil p t μ ∧ geometricCeil p t μ < p * t := by
  rw [geometricCeil, ite_eq_right ht.ne']
  exact GeometricRounding.mem_hom_iff_intertwines one_lt_prime_cast2 ht hμ
theorem geometricCeil_bounds (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ geometricCeil p t μ ∧ geometricCeil p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [geometricCeil]
  · exact ⟨(geometricCeil_bounds_strict ht hμ).1, (geometricCeil_bounds_strict ht hμ).2.le⟩
theorem geometricCeil_eq_of_bounds (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    geometricCeil p t μ = μ * (p : ℝ) ^ n := by
  rw [geometricCeil, ite_eq_right ht.ne', GeometricRounding.unique2 one_lt_prime_cast2 hμ
      (GeometricRounding.mem_hom_iff_intertwines one_lt_prime_cast2 ht hμ) h]
theorem geometricCeil_idempotent (ht : 0 < t) (hμ : 0 < μ) : geometricCeil p (geometricCeil p t μ) μ = geometricCeil p t μ := by
  have h := ht.trans_le (geometricCeil_bounds_strict (p := p) ht hμ).1
  rw [geometricCeil, ite_eq_right ht.ne'] at h
  nth_rw 2 3 [geometricCeil]
  rw [ite_eq_right ht.ne']
  exact geometricCeil_eq_of_bounds h hμ ⟨le_rfl, lt_mul_of_one_lt_left h one_lt_prime_cast2⟩
theorem geometricCeil_eq_or_mul {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    geometricCeil p t' μ = geometricCeil p t μ ∨ geometricCeil p t' μ = p * geometricCeil p t μ := by
  have hp := one_lt_prime_cast2 (p := p)
  obtain ⟨h₁, h₂⟩ := geometricCeil_bounds_strict (p := p) ht hμ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, geometricCeil p t μ = μ * (p : ℝ) ^ n := ⟨_, ite_eq_right ht.ne'⟩
  rw [hn] at h₁ h₂ ⊢
  rcases le_or_gt t' (μ * (p : ℝ) ^ n) with h₃ | h₃
  · exact .inl (geometricCeil_eq_of_bounds (ht.trans h) hμ ⟨h₃, by nlinarith⟩)
  · have e : p * (μ * (p : ℝ) ^ n) = μ * (p : ℝ) ^ (n + 1) := by rw [zpow_add_one₀ (by linarith)]; ring
    exact .inr ((geometricCeil_eq_of_bounds (ht.trans h) hμ (by rw [← e]; constructor <;> nlinarith)).trans e.symm)

variable (γ : BoundedProfile (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
theorem coe_rounded_profile : (γ.roundedProfile.1 μ : ℝ) = geometricCeil p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).2.trans (geometricCeil_bounds (γ.1 μ).2 (one_pos.trans_le hμ.1)).1)
theorem le_rounded_profile : γ.1 μ ≤ γ.roundedProfile.1 μ := by
  rw [← NNReal.coe_le_coe, γ.coe_rounded_profile hμ]
  exact (geometricCeil_bounds (γ.1 μ).2 (one_pos.trans_le hμ.1)).1
theorem eventually_ceil_mul_lambda_le : γ.roundedProfile.1 μ ≤ p * γ.1 μ := by
  rw [← NNReal.coe_le_coe, γ.coe_rounded_profile hμ]
  exact (geometricCeil_bounds (γ.1 μ).2 (one_pos.trans_le hμ.1)).2
theorem rounded_eq_zero_or_geometric : γ.roundedProfile.1 μ = 0 ∨ ∃ n : ℤ, γ.roundedProfile.1 μ = μ * (p : ℝ) ^ n := by
  rw [← NNReal.coe_eq_zero, γ.coe_rounded_profile hμ, geometricCeil]
  split_ifs
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem coe_rounding_excess : (γ.roundingExcess.1 μ : ℝ) = max (geometricCeil p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  rw [← γ.coe_rounded_profile hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (_ - ((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ)) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem coe_rounding_deficit : (γ.roundingDeficit.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - geometricCeil p (γ.1 μ) μ) 0 := by
  rw [← γ.coe_rounded_profile hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) - _) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem rounding_deficit_sub_excess : (γ.roundingDeficit.1 μ - γ.roundingExcess.1 μ : ℝ) = (p + 1) * γ.1 μ /
    2 - geometricCeil p (γ.1 μ) μ := by
  rw [γ.coe_rounding_deficit hμ, γ.coe_rounding_excess hμ, ← neg_sub ((p + 1) * (γ.1 μ : ℝ) / 2), max_zero_sub_max_neg_zero_eq_self]
omit hμ in
theorem rounding_deficit_mul_excess_eq_zero (μ : ℝ) : γ.roundingDeficit.1 μ * γ.roundingExcess.1 μ = 0 := by
  rcases le_total ((γ.smul ((p + 1) / 2)).1 μ) (γ.roundedProfile.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)
theorem rounding_excess_add_deficit_sq : (γ.roundingExcess.1 μ + γ.roundingDeficit.1 μ : ℝ) ^ 2 =
    ((p + 1) * γ.1 μ / 2 - geometricCeil p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.roundingDeficit.1 μ * γ.roundingExcess.1 μ : ℝ) = 0 := by exact_mod_cast γ.rounding_deficit_mul_excess_eq_zero μ
  rw [← γ.rounding_deficit_sub_excess hμ]
  linarith
theorem rounding_balance_identity : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.roundingExcess.1 μ =
    2 * γ.roundedProfile.1 μ + 2 * γ.roundingDeficit.1 μ := by
  have h := γ.rounding_deficit_sub_excess hμ
  rw [← γ.coe_rounded_profile hμ] at h
  apply NNReal.coe_injective
  push_cast
  linarith
omit hμ in
theorem twice_excess_le_mul_rounded (μ : ℝ) : 2 * γ.roundingExcess.1 μ ≤ ((p : ℝ≥0) + 2) * γ.roundedProfile.1 μ :=
  mul_le_mul' le_add_self tsub_le_self
theorem twice_deficit_le_mul_rounded : 2 * γ.roundingDeficit.1 μ ≤ ((p : ℝ≥0) + 2) * γ.roundedProfile.1 μ :=
  calc 2 * γ.roundingDeficit.1 μ ≤ 2 * (((p : ℝ≥0) + 1) / 2 * γ.1 μ) := mul_le_mul' le_rfl tsub_le_self
    _ = ((p : ℝ≥0) + 1) * γ.1 μ := by field_simp
    _ ≤ _ := mul_le_mul' (by gcongr; exact one_le_two) (γ.le_rounded_profile hμ)

end AuxiliaryTheory.PrimeCoordinates.BoundedProfile
