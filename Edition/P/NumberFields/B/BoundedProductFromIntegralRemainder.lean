/- Reading edition
Uses a bounded integral remainder and estimates at infinite places to construct a product
relation with controlled logarithmic house.
-/

import P.NumberFields.I.IntegralCoordinatesAndWittGraphData

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

namespace BoundedProductRelation
variable {F : Type} [Field F] [NumberField F]

theorem place_le_house (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem house_le_of_places_le2 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem logHouse_le_log_add_log {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : logHouse x ≤ Real.log C + Real.log K := by
  unfold logHouse
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (house_le_of_places_le2 _ (by positivity) h))

theorem log_mu_le_log_approximation_factor (hμ : 2 ≤ idealApproximationConstant F) :
    Real.log (idealApproximationConstant F) ≤ logApproximationFactor F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem place_mul2 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem place_sub_le2 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end BoundedProductRelation

open BoundedProductRelation in
theorem product_relation_of_remainder (hR : boundedIntegralRemainder) (hC : NumberFieldConstantBounds) : BoundedProductRelation := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ idealApproximationConstant F := (hC F).2.1
  have hMuBound := log_mu_le_log_approximation_factor hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := logHouse_le_log_add_log (x := ζ - c * φ) (by linarith) (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((place_le_house _ w).trans (le_max_right _ _)) (by linarith))
    have e : logHouse φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * idealApproximationConstant F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (place_le_house (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (place_le_house (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have hRel := place_mul2 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at hRel
      have hsub := place_sub_le2 w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [place_mul2] at hsub
      have hr := hc w
      have hBetaNonneg : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have hCBetaNonneg : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have hPhiNonneg : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤ w (φ : F) * (w (s₀ : F) + idealApproximationConstant F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr hBetaNonneg]
      have hCBetaLe : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + idealApproximationConstant F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have hMaxLe : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have hConstMulLe : idealApproximationConstant F * w (β : F) ≤ idealApproximationConstant F * (max 1 (house (s₀ :
          F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans hMaxLe) (by linarith)
      have hOneLeProd : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := logHouse_le_log_add_log (by linarith) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : logHouse β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : logHouse s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have hDefLog : logApproximationFactor F = Real.log (3 * idealApproximationConstant F) := rfl
    linarith

end ArithmeticCore.NumberFields.CoordDual.Data2
