/- Reading edition
Combines uniformizer automorphisms with uniqueness of power series roots having constant
coefficient one to derive the monic pole root result.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open ArithmeticCore.MilnorWood2.Genus2 HahnSeries

variable {R : Type} [CommRing R]

private theorem of_power_series_coeff_neg (q : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (ofPowerSeries ℤ R q).coeff n = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨m, rfl⟩
  simp at hn
  omega

private theorem eq_single_mul_of_power_series_of_coeff_zero4 (x : R⸨X⸩) (k : ℤ) (hx : ∀ n < k, x.coeff n = 0) :
    x = single k 1 * ofPowerSeries ℤ R (PowerSeries.mk fun n : ℕ => x.coeff (n + k)) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with h | h
  · rw [of_power_series_coeff_neg _ h, hx _ (by omega)]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

private theorem single_one_pow_mul_single_neg_eq_one2 (a : ℕ) :
    (single (1 : ℤ) (1 : R)) ^ a * single (-(a : ℤ)) 1 = 1 := by
  rw [single_pow, single_mul_single]
  simp

private theorem laurent_X_uniformizer :
    (single (1 : ℤ) (1 : R)).coeff 1 = 1 ∧ ∀ n < (1 : ℤ), (single (1 : ℤ) (1 : R)).coeff n = 0 := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [coeff_single_of_ne (by omega)]

private theorem eq_one_of_pow_eq_one_of_const_coeff_one {a : ℕ} (hunit : IsUnit (a : R)) {v : PowerSeries R}
    (hNz2 : PowerSeries.constantCoeff v = 1) (hva : v ^ a = 1) : v = 1 := by
  have hGeom := geom_sum_mul v a
  rw [hva, sub_self] at hGeom
  have hsum : IsUnit (∑ i ∈ Finset.range a, v ^ i) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [map_sum, hNz2] using hunit
  exact sub_eq_zero.mp ((hsum.mul_right_eq_zero).mp hGeom)

theorem root_from_scaled_autos : RootFromScaledAutos := by
  intro hex hGrowthAux3 R _ a y ha hunit hy
  have hs := laurent_X_uniformizer (R := R)
  have hsa := single_one_pow_mul_single_neg_eq_one2 (R := R) a
  have hBase4 : ((1 : Rˣ) : R) = 1 := Units.val_one
  have uniq : ∀ Φ₁ Φ₂ : R⸨X⸩ ≃ₐ[R] R⸨X⸩, IsLeadingScaledAuto 1 Φ₁ → Φ₁ y = single (-(a : ℤ)) 1 → IsLeadingScaledAuto 1 Φ₂ →
      Φ₂ y = single (-(a : ℤ)) 1 → Φ₂ = Φ₁ := by
    intro Φ₁ Φ₂ h₁ hPhiFirstValue h₂ hPhiSecondValue
    have h₁s : IsLeadingScaledAuto 1⁻¹ Φ₁.symm := (((hGrowthAux3 R).2 1).2 Φ₁ h₁).1
    have hθ : IsLeadingScaledAuto 1 (Φ₁.symm.trans Φ₂) := by
      have := (((hGrowthAux3 R).2 1⁻¹).2 Φ₁.symm h₁s).2.1 1 Φ₂ h₂
      rwa [inv_one, one_mul] at this
    set θ := Φ₁.symm.trans Φ₂ with hThetaDef
    have haSpec2 : θ (single (-(a : ℤ)) 1) = single (-(a : ℤ)) 1 := by
      rw [hThetaDef, AlgEquiv.trans_apply, ← hPhiFirstValue, AlgEquiv.symm_apply_apply, hPhiSecondValue, hPhiFirstValue]
    set t := θ (single 1 1) with ht
    have htc := hθ 1 (single 1 1) hs.2
    have htV := eq_single_mul_of_power_series_of_coeff_zero4 t 1 htc.1
    set V := PowerSeries.mk fun n : ℕ => t.coeff (n + 1) with hVDef
    have hV0 : PowerSeries.constantCoeff V = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hVDef, PowerSeries.coeff_mk, Nat.cast_zero, zero_add, ht, htc.2, hs.1]
      simp
    have hPowAux4 : t ^ a * single (-(a : ℤ)) 1 = 1 := by
      rw [ht, ← map_pow, ← haSpec2, ← map_mul, hsa, map_one]
    have extended_coordinate_height_bounds : V ^ a = 1 := by
      apply ofPowerSeries_injective (Γ := ℤ)
      rw [map_pow, map_one]
      rw [htV, mul_pow] at hPowAux4
      calc ofPowerSeries ℤ R V ^ a
          = (single (1 : ℤ) (1 : R) ^ a * single (-(a : ℤ)) 1) * ofPowerSeries ℤ R V ^ a := by
            rw [hsa, one_mul]
        _ = 1 := by rw [← hPowAux4]; ring
    have hV : V = 1 := eq_one_of_pow_eq_one_of_const_coeff_one hunit hV0 extended_coordinate_height_bounds
    have htSpec : θ (single 1 1) = single 1 1 := by
      rw [← ht, htV, hV, (ofPowerSeries ℤ R).map_one, mul_one]
    have hThetaRefl : θ = AlgEquiv.refl :=
      (hex R 1 (single 1 1) (by rw [hBase4]; exact hs.1) hs.2).unique ⟨hθ, htSpec⟩ ⟨(hGrowthAux3 R).1, rfl⟩
    refine AlgEquiv.ext fun x => ?_
    have hx := congrArg (fun Θ : R⸨X⸩ ≃ₐ[R] R⸨X⸩ => Θ (Φ₁ x)) hThetaRefl
    simpa [hThetaDef] using hx
  have hyp := eq_single_mul_of_power_series_of_coeff_zero4 y (-(a : ℤ)) hy.2
  set p := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with hpDef
  have hp0 : PowerSeries.constantCoeff p = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hpDef, PowerSeries.coeff_mk]
    simpa using hy.1
  obtain ⟨r, hr, hr1⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : PowerSeries R)})
    (Polynomial.X ^ a - Polynomial.C p) (Polynomial.monic_X_pow_sub_C p ha.ne') 1
    (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      simp [hp0])
    (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simpa [Polynomial.derivative_X_pow] using hunit)
  have hra : r ^ a = p := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hr
  have hr0 : PowerSeries.constantCoeff r = ((1 : Rˣ) : R) := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hr1
    simpa [sub_eq_zero] using hr1
  set q := PowerSeries.invOfUnit r 1 with hqDef2
  have hrq : r * q = 1 := PowerSeries.mul_invOfUnit r 1 hr0
  set w := single (1 : ℤ) (1 : R) * ofPowerSeries ℤ R q with hwDef
  have hw : w ^ a * y = 1 := by
    have hqp : ofPowerSeries ℤ R q ^ a * ofPowerSeries ℤ R p = 1 := by
      rw [← map_pow, ← map_mul, ← hra, ← mul_pow, mul_comm q r, hrq, one_pow, map_one]
    calc w ^ a * y
        = (single (1 : ℤ) (1 : R) ^ a * single (-(a : ℤ)) 1) *
            (ofPowerSeries ℤ R q ^ a * ofPowerSeries ℤ R p) := by
          rw [hyp, hwDef, mul_pow]; ring
      _ = 1 := by rw [hsa, hqp, one_mul]
  have hw1 : w.coeff 1 = ((1 : Rˣ) : R) := by
    have h := coeff_single_mul_add (r := (1 : R)) (x := ofPowerSeries ℤ R q) (a := (0 : ℤ)) (b := 1)
    rw [zero_add] at h
    rw [hwDef, h, one_mul, ← Nat.cast_zero, ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hqDef2, PowerSeries.constantCoeff_invOfUnit, inv_one]
  have hSmallDiff : ∀ n < (1 : ℤ), w.coeff n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
    rw [hwDef, coeff_single_mul_add, of_power_series_coeff_neg _ (by omega), mul_zero]
  obtain ⟨Ψ, ⟨hΨ, hPsi11⟩, -⟩ := hex R 1 w hw1 hSmallDiff
  have hΦ : IsLeadingScaledAuto 1 Ψ.symm := by
    have := (((hGrowthAux3 R).2 1).2 Ψ hΨ).1
    rwa [inv_one] at this
  have hImageY : Ψ.symm y = single (-(a : ℤ)) 1 := by
    apply Ψ.injective
    rw [AlgEquiv.apply_symm_apply]
    have h₁ : Ψ (single (-(a : ℤ)) 1) * w ^ a = 1 := by
      rw [← hPsi11, ← map_pow, ← map_mul, mul_comm, hsa, map_one]
    calc y = y * (Ψ (single (-(a : ℤ)) 1) * w ^ a) := by rw [h₁, mul_one]
      _ = (w ^ a * y) * Ψ (single (-(a : ℤ)) 1) := by ring
      _ = Ψ (single (-(a : ℤ)) 1) := by rw [hw, one_mul]
  exact ⟨Ψ.symm, ⟨hΦ, hImageY⟩, fun Φ₂ ⟨h₂, hPhiSecondValue⟩ => uniq _ _ hΦ hImageY h₂ hPhiSecondValue⟩

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
