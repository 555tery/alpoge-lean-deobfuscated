/- Reading edition
Controls errors in the reciprocal coordinate recurrence and their successive differences
to prove ‖x(T)‖ ≤ 15n² max 1 ‖λ‖ for nonzero complex n-torsion points.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.L.LegendrePointCoordinateIdentities
import P.AdditionalResults.L.LegendreReciprocalCoordinateRecurrence

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.C.Rho

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem norm_complex_natCast_sq (j : ℕ) : ‖((j : ℂ)) ^ 2‖ = (j : ℝ) ^ 2 := by
  rw [norm_pow, Complex.norm_natCast]

theorem recurrence_norm_error_le (e w r : ℂ) (t R : ℝ) (hR : 2 ≤ R) (ht : 0 ≤ t) (hr : ‖r‖ ≤ R)
    (he : ‖e‖ ≤ t ^ 2) (hw : ‖w‖ ≤ 2 * t) (hSmall33 : 15 * (t * R) ≤ 2) :
    ‖rhoAux e w r - 2 * (1 + r)‖ ≤ 15 * R * t := by
  have hRNonneg : 0 ≤ R := by linarith
  have htRNonneg : 0 ≤ t * R := mul_nonneg ht hRNonneg
  have hq : ‖e * r‖ ≤ t ^ 2 * R := by
    rw [norm_mul]; exact mul_le_mul he hr (norm_nonneg _) (by positivity)
  have htSmall : t ≤ 1 / 15 := by nlinarith
  have htSqR : t ^ 2 * R ≤ 2 / 225 := by nlinarith
  have hq' : ‖e * r‖ ≤ 2 / 225 := hq.trans htSqR
  have hDenomLower : (9 / 10 : ℝ) ≤ ‖1 - e * r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (e * r)
    rw [norm_one] at this; linarith
  have hNonzero : 1 - e * r ≠ 0 := by
    intro h; rw [h, norm_zero] at hDenomLower; norm_num at hDenomLower
  have eq : rhoAux e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold rhoAux; field_simp; ring
  have hQuadBound : ‖3 * (e * r) - (e * r) ^ 2‖ ≤ 4 * (t ^ 2 * R) := by
    calc ‖3 * (e * r) - (e * r) ^ 2‖ ≤ ‖3 * (e * r)‖ + ‖(e * r) ^ 2‖ := norm_sub_le _ _
      _ = 3 * ‖e * r‖ + ‖e * r‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
      _ ≤ 4 * (t ^ 2 * R) := by nlinarith [norm_nonneg (e * r)]
  have h1r : ‖1 + r‖ ≤ 1 + R := by
    calc ‖1 + r‖ ≤ ‖(1 : ℂ)‖ + ‖r‖ := norm_add_le _ _
      _ ≤ 1 + R := by rw [norm_one]; linarith
  have hN1 : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ ≤ 2 * (1 + R) * (4 * (t ^ 2 * R)) := by
    rw [norm_mul, norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1r (by norm_num)) hQuadBound (norm_nonneg _)
      (by positivity)
  have hN2 : ‖4 * w * r‖ ≤ 4 * (2 * t) * R := by
    rw [norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hr (norm_nonneg _)
      (by positivity)
  have hFinalBound : 2 * (1 + R) * (4 * (t ^ 2 * R)) ≤ 8 / 5 * (t * R) := by
    have h1 : t * (1 + R) ≤ 1 / 5 := by nlinarith
    nlinarith
  have hN : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r‖ ≤ 48 / 5 * (t * R) := by
    calc _ ≤ ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ + ‖4 * w * r‖ := norm_add_le _ _
      _ ≤ 48 / 5 * (t * R) := by linarith
  rw [eq, norm_div, norm_pow]
  have hd : (81 / 100 : ℝ) ≤ ‖1 - e * r‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem rho_sq_error_and_difference_bound (l : ℂ) (hl : l ≠ 0) (hNeZero33 : l ≠ 1) (T : (legendreCurveAt l).toAffine.Point) (hT : T ≠ 0)
    (hTNe3 : pointX2 T ≠ 0) (n : ℕ) (η : ℝ) (hEtaNonneg13 : 0 ≤ η) (hK : 30 * (n : ℝ) ^ 2 * η ≤ 2)
    (he : ‖l * (pointX2 T)⁻¹ ^ 2‖ ≤ η ^ 2) (hw : ‖legendreA2Coeff l * (pointX2 T)⁻¹‖ ≤ 2 * η) (i : ℕ)
    (hi : i + 1 ≤ n) :
    (2 * ‖rho2 T i - (i : ℂ) ^ 2‖ ≤ (i : ℝ) * ((i : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        (i • T ≠ 0 → pointX2 (i • T) ≠ 0)) ∧
      (2 * ‖rho2 T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2‖ ≤
          ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        ((i + 1) • T ≠ 0 → pointX2 ((i + 1) • T) ≠ 0)) ∧
      ‖(rho2 T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2) - (rho2 T i - (i : ℂ) ^ 2)‖ ≤
        (i : ℝ) * (30 * (n : ℝ) ^ 2 * η) := by
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using hTNe3⟩, ?_⟩
    · rw [rho_zero]; simp
    · rw [zero_add, rho_one_of_pointX_ne_zero T hTNe3]; simp
    · rw [zero_add, rho_one_of_pointX_ne_zero T hTNe3, rho_zero]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨hLeft, hRight⟩, hd⟩ := ih (by omega)
    have hn1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have c1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have c2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [c2] at hn1
    rw [c1] at hLeft
    have hK0 : 0 ≤ 30 * (n : ℝ) ^ 2 * η := by positivity
    have hR : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hrn : ‖rho2 T (k + 1)‖ ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 : ‖rho2 T (k + 1)‖ ≤
          ‖rho2 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ + ‖((k + 1 : ℕ) : ℂ) ^ 2‖ := by
        calc ‖rho2 T (k + 1)‖ = ‖(rho2 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) + ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
              rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [norm_complex_natCast_sq, c1] at h1
      nlinarith [norm_nonneg (rho2 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)]
    have hNonzero : pointX2 ((k + 1) • T) * pointX2 T ≠ l := by
      intro h
      by_cases hx : pointX2 ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (pointX2 T)⁻¹ ^ 2 * rho2 T (k + 1) = 1 := by
          unfold rho2
          have e : l * (pointX2 T)⁻¹ ^ 2 * (pointX2 T * (pointX2 ((k + 1) • T))⁻¹) =
              l / (pointX2 ((k + 1) • T) * pointX2 T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx hTNe3)]
          exact h.symm
        have hlt : ‖l * (pointX2 T)⁻¹ ^ 2 * rho2 T (k + 1)‖ < 1 := by
          rw [norm_mul]
          calc _ ≤ η ^ 2 * (2 * (n : ℝ) ^ 2) := mul_le_mul he hrn (norm_nonneg _) (by positivity)
            _ < 1 := by nlinarith
        rw [h1, norm_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := normalized_reciprocal_add_sub l hl hNeZero33 ((k + 1) • T) T hT hTNe3 hRight hNonzero
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have hNsmul : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have hRhoRec : rho2 T (k + 1 + 1) + rho2 T k =
        rhoAux (l * (pointX2 T)⁻¹ ^ 2) (legendreA2Coeff l * (pointX2 T)⁻¹) (rho2 T (k + 1)) := by
      unfold rho2; rw [e2, hNsmul]; exact hrec
    have hE := recurrence_norm_error_le (l * (pointX2 T)⁻¹ ^ 2) (legendreA2Coeff l * (pointX2 T)⁻¹) (rho2 T (k + 1)) η (2 * (n : ℝ) ^ 2)
      hR hEtaNonneg13 hrn he hw (by nlinarith)
    have key : (rho2 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (rho2 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) =
        ((rho2 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) - (rho2 T k - (k : ℂ) ^ 2)) +
          (rhoAux (l * (pointX2 T)⁻¹ ^ 2) (legendreA2Coeff l * (pointX2 T)⁻¹) (rho2 T (k + 1)) - 2 * (1 + rho2 T (k + 1))) := by
      rw [← hRhoRec]; push_cast; ring
    have hdiff : ‖(rho2 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
        (rho2 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ ≤ ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by
      rw [key]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (k : ℝ) * (30 * (n : ℝ) ^ 2 * η) + 15 * (2 * (n : ℝ) ^ 2) * η := add_le_add hd hE
        _ = ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by ring
    have hRhoBound : ‖rho2 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2‖ ≤
        ‖(rho2 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (rho2 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ +
          ‖rho2 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
      calc _ = ‖((rho2 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
            (rho2 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)) + (rho2 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ := by
              rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    refine ⟨⟨?_, hRight⟩, ⟨?_, by rw [e2]; exact nz⟩, ?_⟩
    · rw [c1]; exact hLeft
    · rw [c2]; nlinarith
    · rw [c1]; exact hdiff

end

end CyclicIsogenyBounds.C.Rho

namespace CyclicIsogenyBounds.C

open WeierstrassCurve.Affine

theorem torsion_x_complex_norm_bound : torsionXComplexBound := by
  intro l hl hNeZero33 T n hn hBound hT
  by_cases hTNe3 : pointX2 T = 0
  · rw [hTNe3, norm_zero]; positivity
  by_contra hcon
  have hScalarLarge : 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ < ‖pointX2 T‖ := lt_of_not_ge hcon
  have hm1 : (1 : ℝ) ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  have hx0 : 0 < ‖pointX2 T‖ := norm_pos_iff.mpr hTNe3
  have hu : ‖(pointX2 T)⁻¹‖ = ‖pointX2 T‖⁻¹ := norm_inv _
  have hu0 : 0 ≤ ‖(pointX2 T)⁻¹‖ := norm_nonneg _
  have hEtaNonneg13 : 0 ≤ max 1 ‖l‖ * ‖(pointX2 T)⁻¹‖ := by positivity
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(pointX2 T)⁻¹‖) ≤ 2 := by
    have e : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(pointX2 T)⁻¹‖) = (30 * (n : ℝ) ^ 2 * max 1 ‖l‖) / ‖pointX2 T‖ := by
      rw [hu]; field_simp
    rw [e, div_le_iff₀ hx0]
    nlinarith
  have he : ‖l * (pointX2 T)⁻¹ ^ 2‖ ≤ (max 1 ‖l‖ * ‖(pointX2 T)⁻¹‖) ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow]
    have h1 : ‖l‖ ≤ max 1 ‖l‖ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hw : ‖legendreA2Coeff l * (pointX2 T)⁻¹‖ ≤ 2 * (max 1 ‖l‖ * ‖(pointX2 T)⁻¹‖) := by
    rw [norm_mul, legendreA2Coeff, norm_neg]
    have h1 : ‖1 + l‖ ≤ 2 * max 1 ‖l‖ := by
      calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
        _ ≤ 2 * max 1 ‖l‖ := by rw [norm_one]; linarith
    calc ‖1 + l‖ * ‖(pointX2 T)⁻¹‖ ≤ 2 * max 1 ‖l‖ * ‖(pointX2 T)⁻¹‖ := mul_le_mul_of_nonneg_right h1 hu0
      _ = _ := by ring
  obtain ⟨-, ⟨h, -⟩, -⟩ := Rho.rho_sq_error_and_difference_bound l hl hNeZero33 T hT hTNe3 n _ hEtaNonneg13 hK he hw (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn, Rho.rho_eq_zero_of_nsmul_eq_zero T n hBound, zero_sub, norm_neg,
    Rho.norm_complex_natCast_sq] at h
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hK hnn
  nlinarith

end CyclicIsogenyBounds.C
