/- Reading edition
Bounds the valuation of the deviation of normalized reciprocal coordinates from
consecutive squares to prove v(x(T))v(n)² ≤ max 1 v(λ) for nonzero n-torsion points.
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

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain]
variable {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]

theorem valuation_natCast_le_one15 (v : Valuation SampleDomain Γ₀) (n : ℕ) : v (n : SampleDomain) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact v.map_add_le ih (le_of_eq v.map_one)

theorem valuation_rhoAux_sub_le (v : Valuation SampleDomain Γ₀) (e w r : SampleDomain) (η : Γ₀) (hη : η < 1) (he : v e ≤ η)
    (hw : v w ≤ η) (hr : v r ≤ 1) : v (rhoAux e w r - 2 * (1 + r)) ≤ η := by
  have hValLe : v (e * r) ≤ η := by
    rw [v.map_mul]
    calc v e * v r ≤ η * 1 := mul_le_mul' he hr
      _ = η := mul_one η
  have hValLt : v (e * r) < 1 := lt_of_le_of_lt hValLe hη
  have h1 : v (1 - e * r) = 1 := v.map_one_sub_of_lt hValLt
  have hNonzero : 1 - e * r ≠ 0 := by
    intro h; rw [h, v.map_zero] at h1; exact zero_ne_one h1
  have eq : rhoAux e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold rhoAux; field_simp; ring
  rw [eq, map_div₀, map_pow, h1, one_pow, div_one]
  have h1r : v (1 + r) ≤ 1 := v.map_add_le (le_of_eq v.map_one) hr
  have h2 : v (2 : SampleDomain) ≤ 1 := by exact_mod_cast valuation_natCast_le_one15 v 2
  have h3 : v (3 : SampleDomain) ≤ 1 := by exact_mod_cast valuation_natCast_le_one15 v 3
  have h4 : v (4 : SampleDomain) ≤ 1 := by exact_mod_cast valuation_natCast_le_one15 v 4
  have hq : v (3 * (e * r) - (e * r) ^ 2) ≤ η := by
    apply v.map_sub_le
    · rw [v.map_mul]
      calc v 3 * v (e * r) ≤ 1 * η := mul_le_mul' h3 hValLe
        _ = η := one_mul η
    · rw [map_pow, sq]
      calc v (e * r) * v (e * r) ≤ 1 * η := mul_le_mul' hValLt.le hValLe
        _ = η := one_mul η
  apply v.map_add_le
  · rw [v.map_mul, v.map_mul]
    calc v 2 * v (1 + r) * v (3 * (e * r) - (e * r) ^ 2) ≤ 1 * 1 * η :=
          mul_le_mul' (mul_le_mul' h2 h1r) hq
      _ = η := by rw [one_mul, one_mul]
  · rw [v.map_mul, v.map_mul]
    calc v 4 * v w * v r ≤ 1 * η * 1 := mul_le_mul' (mul_le_mul' h4 hw) hr
      _ = η := by rw [one_mul, mul_one]

theorem rho_consecutive_sq_val_bound [CharZero SampleDomain] (v : Valuation SampleDomain Γ₀) (l : SampleDomain) (hl : l ≠ 0) (hNeZero33 : l ≠ 1)
    (T : (legendreCurveAt l).toAffine.Point) (hT : T ≠ 0) (hTNe3 : pointX2 T ≠ 0) (η : Γ₀) (hη : η < 1)
    (he : v (l * (pointX2 T)⁻¹ ^ 2) ≤ η) (hw : v (legendreA2Coeff l * (pointX2 T)⁻¹) ≤ η) (i : ℕ) :
    (v (rho2 T i - (i : SampleDomain) ^ 2) ≤ η ∧ (i • T ≠ 0 → pointX2 (i • T) ≠ 0)) ∧
      (v (rho2 T (i + 1) - ((i + 1 : ℕ) : SampleDomain) ^ 2) ≤ η ∧
        ((i + 1) • T ≠ 0 → pointX2 ((i + 1) • T) ≠ 0)) := by
  have h2 : v (2 : SampleDomain) ≤ 1 := by exact_mod_cast valuation_natCast_le_one15 v 2
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using hTNe3⟩⟩
    · rw [rho_zero]; simp
    · rw [zero_add, rho_one_of_pointX_ne_zero T hTNe3]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨hLeftIH, hRightIH⟩⟩ := ih
    refine ⟨⟨hLeftIH, hRightIH⟩, ?_⟩
    have hr1 : v (rho2 T (k + 1)) ≤ 1 := by
      have : rho2 T (k + 1) = (rho2 T (k + 1) - ((k + 1 : ℕ) : SampleDomain) ^ 2) + ((k + 1 : ℕ) : SampleDomain) ^ 2 := by
        ring
      rw [this]
      exact v.map_add_le (hLeftIH.trans hη.le) (by rw [map_pow]; exact pow_le_one' (valuation_natCast_le_one15 v _) 2)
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
        have hlt : v (l * (pointX2 T)⁻¹ ^ 2 * rho2 T (k + 1)) < 1 := by
          rw [v.map_mul]
          calc _ ≤ η * 1 := mul_le_mul' he hr1
            _ < 1 := by rwa [mul_one]
        rw [h1, v.map_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := normalized_reciprocal_add_sub l hl hNeZero33 ((k + 1) • T) T hT hTNe3 hRightIH hNonzero
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have hNsmul : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have hRhoRec : rho2 T (k + 1 + 1) + rho2 T k =
        rhoAux (l * (pointX2 T)⁻¹ ^ 2) (legendreA2Coeff l * (pointX2 T)⁻¹) (rho2 T (k + 1)) := by
      unfold rho2; rw [e2, hNsmul]; exact hrec
    refine ⟨?_, by rw [e2]; exact nz⟩
    have hE := valuation_rhoAux_sub_le v _ _ _ η hη he hw hr1
    have key : rho2 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : SampleDomain) ^ 2 =
        (rhoAux (l * (pointX2 T)⁻¹ ^ 2) (legendreA2Coeff l * (pointX2 T)⁻¹) (rho2 T (k + 1)) - 2 * (1 + rho2 T (k + 1))) +
          (2 * (rho2 T (k + 1) - ((k + 1 : ℕ) : SampleDomain) ^ 2) - (rho2 T k - (k : SampleDomain) ^ 2)) := by
      rw [← hRhoRec]; push_cast; ring
    rw [key]
    apply v.map_add_le hE
    apply v.map_sub_le _ hk
    rw [v.map_mul]
    calc v 2 * _ ≤ 1 * η := mul_le_mul' h2 hLeftIH
      _ = η := one_mul η

end

end CyclicIsogenyBounds.C.Rho

namespace CyclicIsogenyBounds.C

open WeierstrassCurve.Affine

theorem torsion_x_valuation_bound : torsionXValuationBound := by
  intro SampleDomain _ _ _ Γ₀ _ v l hl hNeZero33 T n hn hNSpec hT
  by_cases hTNe3 : pointX2 T = 0
  · rw [hTNe3, v.map_zero, zero_mul]; exact zero_le'
  have hvx : v (pointX2 T) ≠ 0 := (Valuation.ne_zero_iff v).mpr hTNe3
  have hinv : v (pointX2 T)⁻¹ = (v (pointX2 T))⁻¹ := map_inv₀ v _
  have hm1 : (1 : Γ₀) ≤ max 1 (v l) := le_max_left _ _
  by_cases hη : max 1 (v l) * v (pointX2 T)⁻¹ < 1
  · have hu : v (pointX2 T)⁻¹ ≤ max 1 (v l) * v (pointX2 T)⁻¹ := le_mul_of_one_le_left' hm1
    have hu1 : v (pointX2 T)⁻¹ ≤ 1 := hu.trans hη.le
    have he : v (l * (pointX2 T)⁻¹ ^ 2) ≤ max 1 (v l) * v (pointX2 T)⁻¹ := by
      rw [v.map_mul, map_pow, sq, ← mul_assoc]
      calc v l * v (pointX2 T)⁻¹ * v (pointX2 T)⁻¹ ≤ max 1 (v l) * v (pointX2 T)⁻¹ * 1 :=
            mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl) hu1
        _ = _ := mul_one _
    have hw : v (legendreA2Coeff l * (pointX2 T)⁻¹) ≤ max 1 (v l) * v (pointX2 T)⁻¹ := by
      rw [v.map_mul]
      apply mul_le_mul' _ le_rfl
      rw [legendreA2Coeff, v.map_neg]
      exact v.map_add _ _ |>.trans (by rw [v.map_one])
    obtain ⟨⟨h, -⟩, -⟩ := Rho.rho_consecutive_sq_val_bound v l hl hNeZero33 T hT hTNe3 _ hη he hw n
    rw [Rho.rho_eq_zero_of_nsmul_eq_zero T n hNSpec, zero_sub, v.map_neg, map_pow] at h
    calc v (pointX2 T) * v (n : SampleDomain) ^ 2 ≤ v (pointX2 T) * (max 1 (v l) * v (pointX2 T)⁻¹) := mul_le_mul' le_rfl h
      _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
  · push Not at hη
    have hx : v (pointX2 T) ≤ max 1 (v l) := by
      calc v (pointX2 T) = v (pointX2 T) * 1 := (mul_one _).symm
        _ ≤ v (pointX2 T) * (max 1 (v l) * v (pointX2 T)⁻¹) := mul_le_mul' le_rfl hη
        _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
    calc v (pointX2 T) * v (n : SampleDomain) ^ 2 ≤ max 1 (v l) * 1 :=
          mul_le_mul' hx (pow_le_one' (Rho.valuation_natCast_le_one15 v n) 2)
      _ = max 1 (v l) := mul_one _

end CyclicIsogenyBounds.C
