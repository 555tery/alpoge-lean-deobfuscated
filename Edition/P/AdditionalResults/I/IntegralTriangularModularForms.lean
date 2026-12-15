/- Reading edition
Constructs weight 12m modular forms ΔⁱE4³⁽ᵐ⁻ⁱ⁾ with integral q-coefficients and first
nonzero coefficient equal to 1 at index i.
-/

module
public import P.AdditionalResults.E.EisensteinFourIntegralQCoefficients
public import P.AdditionalResults.D.DiscriminantIntegralQCoefficients

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

private lemma mem_int_map_range_of_integral_coeff {p : PowerSeries ℂ}
    (h : ∀ n, ∃ z : ℤ, p.coeff n = z) :
    p ∈ (PowerSeries.map (Int.castRingHom ℂ)).range :=
  ⟨PowerSeries.mk fun n ↦ (h n).choose, by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact (h n).choose_spec.symm⟩

private lemma integral_coeff_of_mem_int_map_range {p : PowerSeries ℂ}
    (h : p ∈ (PowerSeries.map (Int.castRingHom ℂ)).range) (n : ℕ) : ∃ z : ℤ, p.coeff n = z := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q.coeff n, by simp⟩

theorem exists_integral_form_leading_coeff_one {m i : ℕ} (hi : i ≤ m) :
    ∃ B : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ),
      (∀ τ, B τ = ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m - i))) ∧
      (∀ n, ∃ z : ℤ, (qExpansion 1 B).coeff n = z) ∧ (∀ n < i, (qExpansion 1 B).coeff n = 0) ∧
      (qExpansion 1 B).coeff i = 1 := by
  have hw : ((i : ℕ) : ℤ) * 12 + ((3 * (m - i) : ℕ) : ℤ) * 4 = ((12 * m : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hi]
    ring
  let D : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  have hq : qExpansion 1 (mcast hw ((D.pow i).mul (E₄.pow (3 * (m - i))))) =
      qExpansion 1 ModularForm.discriminant ^ i * qExpansion 1 E₄ ^ (3 * (m - i)) := by
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    rfl
  refine ⟨mcast hw ((D.pow i).mul (E₄.pow (3 * (m - i)))), fun τ ↦ ?_, ?_⟩
  · simp only [D, coe_mcast, coe_mul, coe_pow, Pi.mul_apply, Pi.pow_apply]
    rfl
  rw [hq]
  set weights3 := qExpansion 1 ModularForm.discriminant with hHeightLe2_2
  set qLift := qExpansion 1 E₄ with hqAux6
  have hD0 : weights3.coeff 0 = 0 :=
    PowerSeries.coeff_of_lt_order 0 (by rw [hHeightLe2_2, discriminant_qExpansion_order]; norm_num)
  have hENonneg : qLift.coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
  set r := PowerSeries.mk fun n ↦ weights3.coeff (n + 1) with hr
  have hDAux5 : weights3 = PowerSeries.X * r := by
    ext n
    rcases n with _ | n
    · simp [hD0]
    · simp [r, PowerSeries.coeff_succ_X_mul]
  have hr0 : r.coeff 0 = 1 := by simpa [r] using discriminant_qExpansion_coeff_one
  have hs0 : (r ^ i * qLift ^ (3 * (m - i))).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hr0 hENonneg ⊢
    simp [map_mul, map_pow, hr0, hENonneg]
  have hX : weights3 ^ i * qLift ^ (3 * (m - i)) = PowerSeries.X ^ i * (r ^ i * qLift ^ (3 * (m - i))) := by
    rw [hDAux5, mul_pow, mul_assoc]
  refine ⟨integral_coeff_of_mem_int_map_range ?_, fun n hn ↦ ?_, ?_⟩
  · exact Subring.mul_mem _ (Subring.pow_mem _ (mem_int_map_range_of_integral_coeff
      discriminant_q_coeff_integral) _) (Subring.pow_mem _
      (mem_int_map_range_of_integral_coeff eisenstein_four_q_coeff_integral) _)
  · rw [hX, PowerSeries.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hn]
  · rw [hX, PowerSeries.coeff_X_pow_mul']
    simpa using hs0

end ModularForm
