/- Reading edition
Combines a scaled error inequality with monotonicity of degree adjusted bounds to convert
tangent minor tower estimates into Lang and projective bound statements.
-/

import P.Arithmetic.E.ExplicitPeriodBoundSimplification
import P.Arithmetic.E.ExponentialTowerArithmetic

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly
    ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps ExplicitPeriodBounds

namespace TangentMinorDerivedBounds
variable {S C N E E' : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

theorem scaled_error_le_linear_bound {T S C l A E d : ℕ} {L ℓ : ℝ} (hT : 1 ≤ T) (hA : S ≤ A) (hE : S * (C + l + 3) * T ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) : (S : ℝ) * ((L + T) / d + ℓ + 1) ≤ A * (L / d) + E := by
  have h₁ : S * (T + l + 2) ≤ E := by
    have : T + l + 2 ≤ (C + l + 3) * T := by nlinarith
    exact ((Nat.mul_le_mul_left S this).trans_eq (mul_assoc _ _ _).symm).trans hE
  have h₂ : (S : ℝ) * (T + l + 2) ≤ E := by exact_mod_cast h₁
  have h₃ : (T : ℝ) / d ≤ T := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have h₄ : (S : ℝ) * (L / d) ≤ A * (L / d) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (by positivity)
  have h₅ : (S : ℝ) * (T / d + ℓ + 1) ≤ S * (T + l + 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [add_div]
  linarith

theorem lang_bound_of_dominating_bound (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) S (fun g d => T g d + C g) fun g d L =>
      S g * ((L + T g d) / d + Real.log (N g) + 1)) : ProofSteps.ImportedSharpLangVojtaWith E := by
  intro g P T' m f hF hQ hI F _ _ y hy
  have hA : S g ≤ E g := le_of_product_le (hT g 0) (hE g 0)
  refine (h g P T' m f hF hQ hI F y hy).imp (ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds.exceptional_mono
    (add_le_of_product_le (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (LangVojtaReduction.truncCount_nonneg P y)
  · exact scaled_error_le_linear_bound (hT g _) hA (hE g _) Module.finrank_pos (LangVojtaReduction.log_abs_discr_nonneg35 F)
      (log_le_natLog_add_one _)

theorem projectiveBound_mono_constant (mono : Monotone E) (hE : ∀ g, E ((g + 2) ^ 2) ≤ E' g)
    (h : ProjectiveHeightBound3 (fun g => growthValue E ((g + 2) ^ 2)) fun g d L =>
      E ((g + 2) ^ 2) * (L / d) + E ((g + 2) ^ 2 + d)) :
    ProjectiveHeightBound3 (growthValue E') fun g d L => E' g * (L / d) + E' (g + d) := by
  have le : ∀ g d, E ((g + 2) ^ 2 + d) ≤ E' (g + d) := fun g d =>
    (mono (by nlinarith [Nat.zero_le (g * d), Nat.zero_le (d * d)])).trans (hE (g + d))
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 h6 F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 h6 F x hx hxb).imp
      (ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds.exceptional_mono (le g _))
    fun hH => hH.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hE g))
      (div_nonneg (LangVojtaReduction.log_abs_discr_nonneg35 F) (Nat.cast_nonneg _))) (Nat.cast_le.2 (le g _)))

end TangentMinorDerivedBounds

theorem tangent_minor_derived_bounds : EffectiveTranscendence.TangentMinorDerivedBounds := by
  intro hT
  have hB : ∀ a β, 1 ≤ tangentMinorTowerBound a β :=
      fun a β => by unfold tangentMinorTowerBound; exact one_le_tower_of_pos _ (by norm_num)
  have mono : Monotone mainExponent := fun a b hab => by
    unfold mainExponent
    exact TowerBounds4.tower_mono _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hab) 2))
  unfold MainPeriodSpecializationBound MainSharpLangVojta MainDegreeAdjustedBound
  dsimp only
  exact ⟨sharp_inequalities_and_all_degrees (S := fun g => size (depth g)) (C := fun g => size (count2 g + 1)) (N :=
      fun g => specializationTransferCost g)
      (T := fun g d => tangentMinorTowerBound (g + 1 + d) (auxiliarySizeBound2 g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    TangentMinorDerivedBounds.lang_bound_of_dominating_bound (S := fun g => size (depth g)) (C := fun g =>
        size (count2 g + 1)) (N := fun g => specializationTransferCost g)
      (T := fun g d => tangentMinorTowerBound (g + 1 + d) (auxiliarySizeBound2 g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    TangentMinorDerivedBounds.projectiveBound_mono_constant mono fun g => (hT g 0).2.2.2⟩

end ArithmeticCore.EffectiveTranscendence
