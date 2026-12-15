/- Reading edition
From a Szpiro-type invariant bound for minimal integral curves, derives a Faltings-height
conductor bound, period lower bounds and a discriminant divisor bound, and bundles all
three.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

public section

namespace ArithmeticResults

open Real WeierstrassCurve

private lemma max_c4_c6_pos (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_contra h
  rw [not_lt] at h
  have h4 : W.c₄ = 0 := by
    have h3 : |W.c₄| ^ 3 ≤ 0 := (le_max_left _ _).trans h
    have : |W.c₄| ≤ 0 := by
      by_contra h'
      rw [not_le] at h'
      linarith [pow_pos h' 3]
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have h6 : W.c₆ = 0 := by
    have : W.c₆ ^ 2 ≤ 0 := (le_max_right _ _).trans h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  apply hΔ
  have := W.c_relation
  rw [h4, h6] at this
  linarith

private lemma weighted_radical_pos (W : WeierstrassCurve ℤ) : 0 < (curveWeightedRadical W : ℝ) := by
  unfold curveWeightedRadical weightedRadical
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma invariantSize_complex_of_int (W : WeierstrassCurve ℤ) :
    invariantSize (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [invariantSize, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma max_c4_c6_map_real (W : WeierstrassCurve ℤ) :
    max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [map_c₄, map_c₆, eq_intCast]
  push_cast
  rfl

private lemma exists_invariant_radical_bound (hG : SzpiroInvariantBound) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ≤ C * (curveWeightedRadical W : ℝ) ^ (6 + δ) ∧
      (|W.Δ| : ℝ) ≤ C * (curveWeightedRadical W : ℝ) ^ (6 + δ) := by
  obtain ⟨C, hC⟩ := hG δ hδ
  refine ⟨max C 1, by positivity, fun W hΔ hW => ?_⟩
  have h := hC W hΔ hW
  have hN := (Real.rpow_pos_of_pos (weighted_radical_pos W) (6 + δ)).le
  have hle : C * (curveWeightedRadical W : ℝ) ^ (6 + δ) ≤ max C 1 * (curveWeightedRadical W : ℝ) ^ (6 + δ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hN
  push_cast at h ⊢
  exact ⟨(le_max_left _ _).trans (h.trans hle),
    ((le_max_right _ _).trans h).trans hle⟩

private lemma neg_twelfth_power_bound {S C N δ : ℝ} (hS : 0 < S) (hC : 0 < C) (hN : 0 < N)
    (h : S ≤ C * N ^ (6 + 12 * δ)) :
    C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) ≤ S ^ (-(1 / 12 : ℝ)) := by
  have e : C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) =
      (C * N ^ (6 + 12 * δ)) ^ (-(1 / 12 : ℝ)) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
    congr 2
    ring
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos hS h (by norm_num)

private lemma faltings_conductor_bound (hA : ComplexPeriodLowerBound) (hG : SzpiroInvariantBound) : IntegralFaltingsConductorBound := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := exists_invariant_radical_bound hG (by positivity : 0 < 12 * δ)
  refine ⟨log C / 12, fun W hΔ hW => ?_⟩
  have hMaxPos4 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (max_c4_c6_pos W hΔ)
  have hDiscNeZero : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have hAApplied := hA _ hDiscNeZero
  rw [invariantSize_complex_of_int] at hAApplied
  have hN := weighted_radical_pos W
  have hRpowPos : 0 < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_pos_of_pos hMaxPos4 _
  have hLogLe : log (((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ))) ≤
      log (importedCurveArea (W.map (Int.castRingHom ℂ))) := Real.log_le_log hRpowPos hAApplied
  rw [Real.log_rpow hMaxPos4] at hLogLe
  have hLogIneq := Real.log_le_log hMaxPos4 (hS W hΔ hW).1
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN] at hLogIneq
  unfold importedFaltingsHeightInt
  nlinarith

private lemma period_conductor_lower_bounds (hR : RealPeriodLowerBound) (hP : LatticePeriodLowerBound) (hG : SzpiroInvariantBound) :
    PeriodConductorLowerBounds := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := exists_invariant_radical_bound hG (by positivity : 0 < 12 * δ)
  refine ⟨(1 / 3) * C ^ (-(1 / 12 : ℝ)), by positivity, fun W hΔ hW => ?_⟩
  have hMaxPos4 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (max_c4_c6_pos W hΔ)
  have key := neg_twelfth_power_bound hMaxPos4 hC (weighted_radical_pos W) (hS W hΔ hW).1
  have hpos : 0 ≤ C ^ (-(1 / 12 : ℝ)) * (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ)) := by positivity
  constructor
  · have hDiscNe4 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
      rw [map_Δ, eq_intCast]
      exact_mod_cast hΔ
    have h := hR _ hDiscNe4
    rw [max_c4_c6_map_real] at h
    nlinarith
  · intro L hL ω hω hOmega2
    have h := hP _ L hL ω hω hOmega2
    rw [invariantSize_complex_of_int] at h
    nlinarith

private lemma discriminant_divisor_bound (hD : DivisorCountPowerBound) (hG : SzpiroInvariantBound) : DiscriminantDivisorBound := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := exists_invariant_radical_bound hG (by norm_num : (0 : ℝ) < 1)
  obtain ⟨D, hD'⟩ := hD (δ / 7) (by positivity)
  refine ⟨max D 0 * C ^ (δ / 7), fun W hΔ hW => ?_⟩
  have hn : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [← Nat.card_divisors hn]
  have hN := weighted_radical_pos W
  have h1 := hD' W.Δ.natAbs
  have hcast : ((W.Δ.natAbs : ℕ) : ℝ) = |(W.Δ : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h7 : |(W.Δ : ℝ)| ≤ C * (curveWeightedRadical W : ℝ) ^ (7 : ℕ) := by
    have := (hS W hΔ hW).2
    norm_num at this
    exact this
  have hDiscPowLe : ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) ≤ C ^ (δ / 7) * (curveWeightedRadical W : ℝ) ^ δ := by
    rw [hcast]
    calc |(W.Δ : ℝ)| ^ (δ / 7) ≤ (C * (curveWeightedRadical W : ℝ) ^ (7 : ℕ)) ^ (δ / 7) :=
          Real.rpow_le_rpow (abs_nonneg _) h7 (by positivity)
      _ = C ^ (δ / 7) * (curveWeightedRadical W : ℝ) ^ δ := by
          rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          congr 2
          push_cast
          ring
  have hnn : 0 ≤ ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := by positivity
  calc ((W.Δ.natAbs.divisors.card : ℕ) : ℝ) ≤ D * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := h1
    _ ≤ max D 0 * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ max D 0 * (C ^ (δ / 7) * (curveWeightedRadical W : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left hDiscPowLe (le_max_right _ _)
    _ = max D 0 * C ^ (δ / 7) * (curveWeightedRadical W : ℝ) ^ δ := by ring

theorem integral_bounds_of_invariant_bound : IntegralBoundsOfInvariantBound := fun hA hR hP hD hG =>
  ⟨faltings_conductor_bound hA hG, period_conductor_lower_bounds hR hP hG, discriminant_divisor_bound hD hG⟩

end ArithmeticResults
