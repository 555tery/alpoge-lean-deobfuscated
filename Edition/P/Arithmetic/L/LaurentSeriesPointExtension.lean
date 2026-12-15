/- Reading edition
Constructs a point on the Laurent series field by evaluating constant coefficients and
proves that the extension preserves the stipulated point condition.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open ArithmeticCore.V PowerSeries

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.HenselSpecialization

variable {K E : Type} [Field K] [Field E]

private def constantCoeffSubring (z : RationalPoint2 K E) : Subring (LaurentSeries K) :=
  (z.A.comap (constantCoeff : PowerSeries K →+* K)).map (HahnSeries.ofPowerSeries ℤ K)

private def constantCoeffHom2 (z : RationalPoint2 K E) : constantCoeffSubring z →+* E :=
  (z.φ.comp ((constantCoeff : PowerSeries K →+* K).restrict _ z.A fun _ h => h)).comp
    (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm.toRingHom

private def laurentSeriesPoint (z : RationalPoint2 K E) : RationalPoint2 (LaurentSeries K) E :=
  ⟨constantCoeffSubring z, constantCoeffHom2 z⟩

private theorem power_series_mem_and_val (z : RationalPoint2 K E) (p : PowerSeries K)
    (hp : constantCoeff p ∈ z.A) :
    (p : LaurentSeries K) ∈ (laurentSeriesPoint z).A ∧
      (laurentSeriesPoint z).val (p : LaurentSeries K) = z.val (constantCoeff p) := by
  have hmem : HahnSeries.ofPowerSeries ℤ K p ∈ (laurentSeriesPoint z).A :=
    Subring.mem_map.2 ⟨p, hp, rfl⟩
  refine ⟨hmem, ?_⟩
  have hsymm : (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm ⟨_, hmem⟩ = ⟨p, hp⟩ := by
    apply (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).injective
    ext
    simp
  simp only [RationalPoint2.val, hmem, hp, ↓reduceDIte]
  change constantCoeffHom2 z ⟨_, hmem⟩ = _
  simp only [constantCoeffHom2, RingHom.comp_apply]
  congr 1
  ext
  exact congrArg (fun q => constantCoeff (Subtype.val q)) hsymm

private theorem val_zero2 (z : RationalPoint2 K E) : z.val 0 = 0 := by
  simp only [RationalPoint2.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

private theorem inv_coe_power_series (p : PowerSeries K) (h : constantCoeff p ≠ 0) :
    (p : LaurentSeries K)⁻¹ = ((p⁻¹ : PowerSeries K) : LaurentSeries K) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← map_mul, PowerSeries.inv_mul_cancel p h, map_one]

private theorem power_series_mem_or_inv_val_zero (z : RationalPoint2 K E) (hz : IsFieldPlace z) (p : PowerSeries K) :
    (p : LaurentSeries K) ∈ (laurentSeriesPoint z).A ∨
      ((p : LaurentSeries K)⁻¹ ∈ (laurentSeriesPoint z).A ∧
        (laurentSeriesPoint z).val (p : LaurentSeries K)⁻¹ = 0) := by
  by_cases hA : constantCoeff p ∈ z.A
  · exact Or.inl (power_series_mem_and_val z p hA).1
  obtain ⟨h, h0⟩ := (hz (constantCoeff p)).resolve_left hA
  have hc : constantCoeff p ≠ 0 := by
    rintro hc
    rw [hc] at hA
    exact hA z.A.zero_mem
  have hinv : constantCoeff p⁻¹ ∈ z.A := by rwa [PowerSeries.constantCoeff_inv]
  right
  rw [inv_coe_power_series p hc]
  refine ⟨(power_series_mem_and_val z _ hinv).1, ?_⟩
  rw [(power_series_mem_and_val z _ hinv).2, PowerSeries.constantCoeff_inv, h0]

theorem exists_laurent_series_extension (z : RationalPoint2 K E) (hz : IsFieldPlace z) :
    ∃ z' : RationalPoint2 (LaurentSeries K) E, IsFieldPlace z' ∧ ∀ p : PowerSeries K,
      PowerSeries.constantCoeff p ∈ z.A →
      (p : LaurentSeries K) ∈ z'.A ∧
        z'.val (p : LaurentSeries K) = z.val (PowerSeries.constantCoeff p) := by
  refine ⟨laurentSeriesPoint z, fun x => ?_, fun p hp => power_series_mem_and_val z p hp⟩
  rcases ValuationRing.isInteger_or_isInteger (PowerSeries K) x with ⟨p, rfl⟩ | ⟨q, hq⟩
  · exact power_series_mem_or_inv_val_zero z hz p
  by_cases hConstZero3 : constantCoeff q = 0
  · have hmem : constantCoeff q ∈ z.A := by
      rw [hConstZero3]
      exact z.A.zero_mem
    right
    rw [← hq]
    refine ⟨(power_series_mem_and_val z q hmem).1, ?_⟩
    rw [LaurentSeries.coe_algebraMap, (power_series_mem_and_val z q hmem).2, hConstZero3, val_zero2]
  · have hx : x = ((q⁻¹ : PowerSeries K) : LaurentSeries K) := by
      rw [← inv_inv x, ← hq]
      exact inv_coe_power_series q hConstZero3
    rw [hx]
    exact power_series_mem_or_inv_val_zero z hz _

end ArithmeticCore.ImportedLogarithmicSpecialAck.HenselSpecialization
