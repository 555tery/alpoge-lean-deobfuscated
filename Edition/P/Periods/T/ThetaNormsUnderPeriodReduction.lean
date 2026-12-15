/- Reading edition
Shows that elementary period reductions preserve the Siegel condition and describes how
theta norms change under integral translations, unimodular congruences, and partial
inversion.
-/

import P.Periods.T.ThetaTransformationUnderSymplecticMaps
import P.Periods.I.IntegralSiegelChangesAndThetaLaws
import P.Periods.P.PartialInversionOfThetaSeries

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem ForwardStep.siegelProof (s : ForwardStep Ω W) (h : CellAssignment Ω) : CellAssignment W := by
  cases s with
  | translate S hS => exact siegel_add_intSymm h hS
  | rotate U hU => exact siegel_congr h hU
  | invert i => exact siegel_partialInversion h i

theorem exists_theta_norm_translate (h : CellAssignment Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm) (c : V ν) :
    ∃ a, ‖thetaChar (Ω + S.map (↑)) c‖ = ‖thetaChar Ω a‖ := by
  obtain ⟨T, hT⟩ := exists_thetaTransformation_translate hS
  obtain ⟨a, ha⟩ := (hT Ω h).exists_scaled_witness c
  exact ⟨a, by simp [ha]⟩

theorem exists_theta_norm_unimodular (h : CellAssignment Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) (c : V ν) :
    ∃ a, ‖thetaChar ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖thetaChar Ω a‖ := by
  obtain ⟨T, hT⟩ := exists_thetaTransformation_congr hU
  obtain ⟨a, ha⟩ := (hT Ω h).exists_scaled_witness c
  exact ⟨a, by simp [ha]⟩

theorem exists_theta_norm_sq_partial_inv (h : CellAssignment Ω) (i : ν) (c : V ν) :
    ∃ a, ‖thetaChar (partialInversion i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖thetaChar Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (isThetaTransformation_partialInversion h i).exists_scaled_witness c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using diag_im_pos2 h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc, mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end PeriodLatticeRealization
