/- Reading edition
Uses divergence of the norm of j at the cusp to prove its range is infinite and determine
complex polynomials by their values on that range.
-/

module

public import P.AdditionalResults.I.IntegralJInvariantQExpansion
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Filter Topology EisensteinSeries

open scoped MatrixGroups

noncomputable section

namespace ModularInvariant

theorem tendsto_norm_j_atImInfty :
    Tendsto (fun τ : ℍ ↦ ‖jInvariant τ‖) atImInfty atTop := by
  have hE : Tendsto (fun τ : ℍ ↦ E₄ τ) atImInfty (𝓝 1) := by
    have h := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
    rwa [E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  have hEThree : Tendsto (fun τ : ℍ ↦ ‖E₄ τ ^ 3‖) atImInfty (𝓝 1) := by
    simpa using ((hE.pow 3).norm)
  have hΔ : Tendsto (fun τ : ℍ ↦ discriminant τ) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ discriminant_isZeroAtImInfty
      (Eventually.of_forall discriminant_ne_zero)
  have hinv := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp hΔ
  refine (hEThree.pos_mul_atTop one_pos hinv).congr fun τ ↦ ?_
  simp [jInvariant, div_eq_mul_inv]

theorem infinite_range_j : (Set.range jInvariant).Infinite := by
  intro hfin
  obtain ⟨C, hC⟩ := hfin.isBounded.exists_norm_le
  obtain ⟨τ, hτ⟩ := (tendsto_norm_j_atImInfty.eventually_gt_atTop C).exists
  exact (hC _ ⟨τ, rfl⟩).not_gt hτ

theorem eq_of_eval_j_eq {P Q : ℂ[X]}
    (h : ∀ τ : ℍ, P.eval (jInvariant τ) = Q.eval (jInvariant τ)) : P = Q := by
  refine sub_eq_zero.mp (eq_zero_of_infinite_isRoot _ (infinite_range_j.mono ?_))
  rintro _ ⟨τ, rfl⟩
  simp [IsRoot, h τ]

end ModularInvariant
