/- Reading edition
Combines admissible arithmetic data for elements bounded at infinite places with height
and radical estimates to establish the stated tower parameter bounds.
-/

import P.ExplicitBounds.I.IntegralRelationsFromFactorizations
import P.ExplicitBounds.B.BoundedIntegralBezoutIdentity
import P.ExplicitBounds.A.AssignmentNormBoundsFromHeightGap
import P.ExplicitBounds.I.IntegralAssignmentHeightBounds
import P.ExplicitBounds.B.BalancingAlgebraicIntegerPowers
import P.ExplicitBounds.A.ArchimedeanHeightNormalization
import P.ExplicitBounds.I.IdealRadicalsOfFractionCoordinates
import P.ExplicitBounds.S.SmallIntegralFractionCoordinates
import P.ExplicitBounds.B.BoundedPowerFactorization
import P.ExplicitBounds.A.ArithmeticEncodingAndHeightEstimates

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open NumberField Module

private theorem exists_admissible_data {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    {X : F} (hNeZero16 : X ≠ 0) (hX1 : X ≠ 1)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) :
    ∃ R : IntegralRelationData F r, R.AdmissibleBounds X := by
  obtain ⟨a, c, hc, hac, quarterMin, hLogHouseA, hHouseDiff, hnc, hgcd⟩ :=
    exists_bounded_fraction_coordinates X (3 * finrank ℚ F + 1) (by positivity) hX
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hNeZero16 hcF (by simpa using hac.symm)
  have hb : c - a ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hX1 (mul_right_cancel₀ hcF (by rw [← hac, one_mul]))
  have hHeightBound26 := sum_idealLogRadical_le_fraction a c ha hc hb
  rw [hac, mul_div_cancel_right₀ _ hcF] at hHeightBound26
  obtain ⟨uA, nA, a₂, hna, hUnitA, hSplitA, hDecompA, hRemA⟩ := exists_splitting_of_ker_le_range r hr a ha
  obtain ⟨ub, nb, b₂, hnb, hUnitB, hSplitB, hDecompB, hRemB⟩ := exists_splitting_of_ker_le_range r hr (c - a) hb
  obtain ⟨uC, nc, c₂, hTransformC, sc₁, hSplitC, sc₂, sc₃⟩ := exists_splitting_of_ker_le_range r hr c hc
  obtain ⟨ζ, α, alphaProduct, hsa, eα, hBalanceA⟩ := exists_balancing_factors r (by omega) a ha
  obtain ⟨ξ, β, betaProduct, hSb, eβ, hBalanceB⟩ := exists_balancing_factors r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, hLogMLe, hLogMUpper2, hHouseStart⟩ := exists_bounded_bezout_identity a c hc
  exact ⟨⟨a, c, uA, ub, uC, nA, nb, nc, a₂, b₂, c₂, ζ, α, ξ, β, alphaProduct, betaProduct, s₀, t₀, M₀, hSplitA, hSplitB, hSplitC, eα,
      eβ, hLogMLe, hc, hna, hnb, hTransformC, hsa, hSb, hM⟩,
    { hX := hac, ha, hb, quarterMin, hLogHouseA, hHouseDiff, nc := hnc, gcd := hgcd, radius2 := hHeightBound26.trans (by gcongr)
      alphaProduct := ⟨hUnitA, hDecompA, hRemA⟩, betaProduct := ⟨hUnitB, hDecompB, hRemB⟩, sc := ⟨sc₁, sc₂,
          sc₃⟩, hBalanceA, hBalanceB, hLogMUpper2, hHouseStart }⟩

private theorem bounds_of_admissible_data {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (δ : ℝ) (X : F) (R : IntegralRelationData F r) (hR : R.AdmissibleBounds X)
    (hGapLe : δ * StatementData.ht X - (7 * finrank ℚ F + 5) ≤ StatementData.ht X - StatementData.logarithmicRadical2 X)
    (hBound16 : (heightThreshold3 (finrank ℚ F) r : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤
        StatementData.ht X) :
    ArithmeticCore.HeightElimination.FactorizationData (finrank ℚ F) r δ (StatementData.ht X) (heightThreshold3
        (finrank ℚ F) r * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F)
        (relationAssignment R) := by
  obtain ⟨hBoundSpec, hGeomLe, hunit, hUpper⟩ := assignment_logHouse_bounds r hr X R hR hBound16
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := assignment_norm_bounds_of_height_gap r hr δ X R hR hGapLe hBound16
  exact ⟨aeval_relation_eq_zero R, ⟨hc, hm⟩, hBoundSpec, hGeomLe, hunit, hUpper, hnc, hlo, hhi⟩

private theorem five_le_tower_param (d r : ℕ) : 5 ≤ heightThreshold3 d r := by
  have := Nat.one_le_pow 3 (d + 1) d.succ_pos
  unfold heightThreshold3 bezoutConstant
  linarith [Nat.zero_le ((d + 1) * r ^ 4)]

theorem tower_param_bounds : ArithmeticCore.HeightElimination.factorizationStatement heightThreshold3 := by
  intro F _ _ d r hd hr δ x hDeltaNonneg hδ1 _ _ hHeightBound26 hBound16
  subst hd
  have h5 : (5 : ℝ) ≤ heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
    (Nat.cast_le.2 (five_le_tower_param _ r)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_onePlusLogAbsDiscriminant F))
  obtain ⟨X, hNeZero16, hX1, hX, hXSpec, hGapLe⟩ :=
    exists_archimedean_normalization x δ hDeltaNonneg.le hδ1 hHeightBound26 (h5.trans hBound16)
  obtain ⟨R, hR⟩ := exists_admissible_data r hr hNeZero16 hX1 hX
  exact ⟨StatementData.ht X, relationAssignment R, hXSpec, bounds_of_admissible_data r hr _ X R hR hGapLe (hBound16.trans hXSpec)⟩

end ArithBounds.NumberFieldReduction2
