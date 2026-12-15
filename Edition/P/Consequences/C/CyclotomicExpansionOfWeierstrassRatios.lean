/- Reading edition
Constructs a shifted expansion of the scaled Weierstrass difference ratio with cyclotomic
integer coefficients whose leading coefficient divides a power of p.
-/

module
public import P.Consequences.M.MatrixAgreementAndModularLifting
public import P.Consequences.L.LatticeInvariantsAsEisensteinPart2
public import P.Consequences.F.FrickeAndKroneckerPropertyStatements
public import P.Consequences.Q.QPowerSeriesExpansionAlgebraPart2
public import P.Consequences.A.AnalyticityAndUniquenessOfQSeriesPart2
public import P.Consequences.I.InverseDiscriminantIntegralQSeriesPart2
public import P.Consequences.T.TorsionWeierstrassPSeriesExpansion
public import P.Consequences.C.CyclotomicDenominatorsOfTorsionSeries
public import P.Consequences.L.LeadingTermOfTorsionSeriesDifferences

@[expose] public section

namespace ArithmeticResults.recursiveStep

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private lemma mem_map_subtype_range_of_coeff_mem {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : ∀ n, PowerSeries.coeff n φ ∈ S) : φ ∈ (PowerSeries.map S.subtype).range :=
  ⟨PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private lemma coeff_mem_of_mem_map_subtype_range {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : φ ∈ (PowerSeries.map S.subtype).range) (n : ℕ) : PowerSeries.coeff n φ ∈ S := by
  obtain ⟨ψ, rfl⟩ := h
  rw [PowerSeries.coeff_map]
  exact (PowerSeries.coeff n ψ).2

theorem scaled_wp_ratio_integral_expansion (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      (∀ n, PowerSeries.coeff n β ∈ cyclotomicIntegers p) ∧
      hasShiftedQExpansion p (2 * p) (fun τ => (p : ℂ) ^ 24 * wpDifferenceRatio p a b τ) β ∧
      y ∈ cyclotomicIntegers p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
      PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
  have hp : 0 < p := (level_bounds_of_one_lt p).pos
  set c : ℂ := -(4 * (π : ℂ) ^ 2) with hcDef
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  have hc : c ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  set D := torsionVectorSeries p a - torsionVectorSeries p b with hDDef2
  obtain ⟨d, hdNonneg, hd⟩ := inv_discriminant_integral_qSeries p hp
  set hInvol := PowerSeries.map (Int.castRingHom ℂ) d with hSeriesMap
  have hS := ((torsionWeierstrassP_series_expansion p a ha).sub2 (torsionWeierstrassP_series_expansion p b hb)).const_mul2
      ((p : ℂ) ^ 2 / c)
  have hFactorEq11 : PowerSeries.C ((p : ℂ) ^ 2 / c) *
      (PowerSeries.C c * torsionVectorSeries p a - PowerSeries.C c * torsionVectorSeries p b) =
      PowerSeries.C ((p : ℂ) ^ 2) * D := by
    rw [hDDef2, ← mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hc]
  rw [hFactorEq11] at hS
  have hT := (hS.pow hp 12).mul hp (hd.mul hp hd)
  refine ⟨(PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (hInvol * hInvol), ?_⟩
  obtain ⟨r, m, y, hy, -, hz, hlead⟩ := wp_diff_first_coeff_dvd_level_pow p a b ha hb hab hab'
  obtain ⟨D', hD'⟩ := (PowerSeries.X_pow_dvd_iff (n := r) (φ := D)).2 hz
  have hCoeffEq6 : PowerSeries.coeff r D = PowerSeries.constantCoeff D' := by
    rw [hD', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul D' r 0,
      zero_add]
  have hDistNonneg : PowerSeries.constantCoeff hInvol = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hSeriesMap, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hdNonneg, map_one]
  set G := (PowerSeries.C ((p : ℂ) ^ 2) * D') ^ 12 * (hInvol * hInvol) with hGDef
  have hβ : (PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (hInvol * hInvol) = PowerSeries.X ^ (12 * r) * G := by
    rw [hD', hGDef]
    ring
  have hSeriesMemRange : hInvol ∈ (PowerSeries.map (cyclotomicIntegers p).subtype).range :=
    mem_map_subtype_range_of_coeff_mem fun n => by
      rw [hSeriesMap, PowerSeries.coeff_map]
      exact intCast_mem _ _
  have hScaledDMemRange :
      PowerSeries.C ((p : ℂ) ^ 2) * D ∈ (PowerSeries.map (cyclotomicIntegers p).subtype).range :=
    mem_map_subtype_range_of_coeff_mem fun n => by
      rw [PowerSeries.coeff_C_mul]
      exact level_sq_mul_wp_diff_coeff_mem p a b ha hb n
  refine ⟨12 * r, 24 + 12 * m, y ^ 12,
    coeff_mem_of_mem_map_subtype_range (mul_mem (pow_mem hScaledDMemRange 12) (mul_mem hSeriesMemRange hSeriesMemRange)), ?_,
    pow_mem hy 12, fun N hN => ?_, ?_⟩
  · convert hT using 2
    · ring
    · rename_i τ
      have hΔ := ModularForm.discriminant_ne_zero τ
      simp only [wpDifferenceRatio, latticeDisc_eq_discriminant, hcDef]
      field_simp
      ring
  · rw [hβ, PowerSeries.coeff_X_pow_mul']
    simp [show ¬12 * r ≤ N by omega]
  · have hX := PowerSeries.coeff_X_pow_mul G (12 * r) 0
    rw [zero_add] at hX
    rw [hβ, hX, PowerSeries.coeff_zero_eq_constantCoeff_apply, hGDef]
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_C, hDistNonneg, mul_one, ← hCoeffEq6]
    calc _ = ((p : ℂ) ^ 2 * (PowerSeries.coeff r D * y)) ^ 12 := by ring
      _ = _ := by rw [show PowerSeries.coeff r D * y = (p : ℂ) ^ m from hlead]; ring

end ArithmeticResults.recursiveStep
