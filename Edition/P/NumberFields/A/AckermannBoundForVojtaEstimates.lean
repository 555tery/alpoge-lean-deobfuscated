/- Reading edition
Bounds the imported base estimate by an exponential tower and uses iteration to bound the
imported Vojta estimate by Ackermann level twelve.
-/

import P.Vojta.A.AckermannBoundsForEffectiveGrowth
import P.NumberFields.E.ExplicitHeightReductionStatements
import P.NumberFields.N.NumberFieldHeightRecursionProperties

namespace ArithmeticCore.NumberFields
open E E.TowerArith V.Vojta NumberField Module
open StatementData (expTower)

section
variable {B : ℕ → ℕ} (hB : ∀ j, B j ≤ expTower 8 (j + 180))
include hB

theorem imported_base_bound_below_tower (k : ℕ) : ImportedBelow 6 (k + 20) 170 (Constants2.ExplicitInequalities2.importedBaseBound B k) := by
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → ImportedBelow h (k + 20) 0 j := fun hj =>
    tower_bound_of_le_two_pow (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), B j ≤ 2 ^ 2 ^ expTower 6 (k + 20 + 160) := fun j hj =>
    (hB j).trans (tower_mono10 8 (by have := Finset.mem_range.1 hj; omega))
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have hProdBound : ImportedBelow 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show ImportedBelow 6 (k + 20) 160 (2 ^ 2 ^ expTower 6 (k + 20 + 160)) from le_rfl)).of_le2 hsum
  exact ((((small le_rfl).compare_rescaled_matrices (small (h := 5) le_rfl))).add hProdBound).mono (by decide)

theorem imported_vojta_bound_le_ack (g : ℕ) : Constants2.ExplicitInequalities2.importedVojtaBound B g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  refine (iterate_amplify_le_ack_iterate (fun k => ?_) 7 g).trans (iterate_ack_le_ack_succ 11 5 g)
  refine le_trans (imported_base_bound_below_tower hB k) (le_trans (tower_le_ack_four 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := eight_mul_two_pow_le_ack_add_three (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega
end

theorem Constants2.ExplicitInequalities2.EffectiveHeightBounds2.mono {G G' : ℕ → ℕ} (h : Constants2.ExplicitInequalities2.EffectiveHeightBounds2 G) (le : ∀ g, G g ≤ G' g) :
    Constants2.ExplicitInequalities2.EffectiveHeightBounds2 G' := by
  have bounded : ∀ {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ}, Bounded2 (G g) H → Bounded2 (G' g) H := fun hH =>
    ⟨hH.1.trans (le _), hH.2.trans (Nat.pow_le_pow_right two_pos (le _))⟩
  have reductionDefect : ∀ {σ F : Type} [CommRing F] {g : ℕ} {t : σ → F}, Exceptional2 (G g) t → Exceptional2 (G' g) t :=
    fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, bounded hH, h₁⟩
  have dyadicThreshold : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], parameterBound4 (G g) F ≤ parameterBound4 (G' g) F :=
    fun g F _ _ => (height_recursion_properties F).2.1 _ _ (le g)
  have rel : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F],
      (finrank ℚ F : ℝ) * parameterBound4 (G g) F ≤ finrank ℚ F * parameterBound4 (G' g) F :=
    fun g F _ _ => mul_le_mul_of_nonneg_left (dyadicThreshold g F) (Nat.cast_nonneg _)
  obtain ⟨frames, coneMetricMatrix, pairing_radical_bound, curve_regime_input, periodBounds_simplify⟩ := h
  refine ⟨fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ x v h₃ => ?_, fun g σ ν B _ _ _ _ _ _ β ρ h₁ h₂ F _ _ x v h₃ => ?_,
    fun g n h₁ F _ _ x => ?_, fun g n N Φ h₁ h₂ h₃ h₄ F _ _ x h₅ h₆ => ?_,
    fun g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F _ _ y h₅ => ?_⟩
  · exact (frames g σ ν ρ h₁ h₂ F x v h₃).imp reductionDefect fun h a b ha hb => (h a b ha hb).trans (add_le_add le_rfl (rel g F))
  · exact (coneMetricMatrix g σ ν B β ρ h₁ h₂ F x v h₃).imp
      (fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, ⟨hH.1, hH.2.1.trans (le g), fun α => (hH.2.2 α).trans (le g)⟩, h₁⟩)
      fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (pairing_radical_bound g n h₁ F x).imp reductionDefect fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (curve_regime_input g n N Φ h₁ h₂ h₃ h₄ F x h₅ h₆).imp
      (fun ⟨H, k, h₀, hk, hH, h₁⟩ => ⟨H, k, h₀, hk, bounded hH, h₁⟩) fun h => h.trans (rel g F)
  · exact (periodBounds_simplify g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F y h₅).imp reductionDefect fun h => h.trans (add_le_add le_rfl (dyadicThreshold g F))

end ArithmeticCore.NumberFields
