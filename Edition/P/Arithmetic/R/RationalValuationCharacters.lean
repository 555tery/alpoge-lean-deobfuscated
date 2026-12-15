/- Reading edition
Defines the unit of the value group attached to a nonzero element, checks it matches the
valuation, and uses it to produce rational valuation characters and extensions of
valuation subrings.
-/

import P.Arithmetic.H.HeightBoundReductionChain

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.MaximalJacobianDerivation

private noncomputable def hStageStep {L : Type} [Field L] (valSubring4 : ValuationSubring L) (y : L) :
    (valSubring4.ValueGroup)ˣ := by
  classical
  exact if hy : y = 0 then 1 else Units.mk0 (valSubring4.valuation y) ((map_ne_zero _).mpr hy)

private lemma value_group_unit_eq_valuation {L : Type} [Field L] (valSubring4 : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    (hStageStep valSubring4 y : valSubring4.ValueGroup) = valSubring4.valuation y := by
  simp [hStageStep, hy]

theorem exists_rational_valuation_character_ne_zero {L : Type} [Field L] (valSubring4 : ValuationSubring L) {x : L} (hx : x ≠ 0)
    (hWitness : valSubring4.valuation x ≠ 1) : ∃ l : L → ℚ, IsValuationCharacter valSubring4 l ∧ l x ≠ 0 := by
  let g : Additive (valSubring4.ValueGroup)ˣ := Additive.ofMul (hStageStep valSubring4 x)
  have hi : Function.Injective (zmultiplesHom _ g) := by
    refine (injective_iff_map_eq_zero _).mpr fun n hn => ?_
    have h1 : (hStageStep valSubring4 x) ^ n = 1 := congrArg Additive.toMul hn
    have h2 : (valSubring4.valuation x) ^ n = 1 := by
      rw [← value_group_unit_eq_valuation valSubring4 hx, ← Units.val_zpow_eq_zpow_val, h1, Units.val_one]
    exact (zpow_eq_one_iff_right₀ zero_le hWitness).mp h2
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom _ hi
    (Int.castAddHom ℚ)
  refine ⟨fun y => f (Additive.ofMul (hStageStep valSubring4 y)), ⟨fun y z hy hz => ?_, fun y hy => ?_⟩, ?_⟩
  · have : hStageStep valSubring4 (y * z) = hStageStep valSubring4 y * hStageStep valSubring4 z := by
      ext
      simp [value_group_unit_eq_valuation valSubring4 (mul_ne_zero hy hz), value_group_unit_eq_valuation valSubring4 hy, value_group_unit_eq_valuation valSubring4 hz]
    simp only [this, ofMul_mul, map_add]
  · have : hStageStep valSubring4 y = 1 := by
      by_cases hy0 : y = 0
      · simp [hStageStep, hy0]
      · ext
        simp [value_group_unit_eq_valuation valSubring4 hy0, hy]
    simp [this]
  · have := DFunLike.congr_fun hf 1
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, zmultiplesHom_apply, one_smul,
      Int.coe_castAddHom, Int.cast_one] at this
    simp [g, this]

theorem exists_valuation_subring_extension3 {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ valSubring4 : ValuationSubring L, ∀ x : K, algebraMap K L x ∈ valSubring4 ↔ x ∈ O := by
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map (algebraMap K L)).exists_le_valuationSubring
  refine ⟨B, fun x => ⟨fun hx => ?_, fun hx => hle ⟨x, hx, rfl⟩⟩⟩
  by_contra hNotMem59
  have hx0 : x ≠ 0 := by rintro rfl; exact hNotMem59 O.zero_mem
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hNotMem59
  let y : (O.toLocalSubring.map (algebraMap K L)).toSubring :=
    ⟨algebraMap K L x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L x, hx⟩, Subtype.ext ?_⟩
    change algebraMap K L x⁻¹ * algebraMap K L x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨⟨z, w, hw, rfl⟩, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  have : algebraMap K L x⁻¹ * algebraMap K L w = 1 := congrArg Subtype.val hz
  rw [← map_mul, ← map_one (algebraMap K L), (algebraMap K L).injective.eq_iff,
    inv_mul_eq_iff_eq_mul₀ hx0, mul_one] at this
  exact hNotMem59 (this ▸ hw)

end ArithmeticCore.ImportedLogarithmicSpecialAck.MaximalJacobianDerivation
