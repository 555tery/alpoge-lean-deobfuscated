/- Reading edition
Uses the constant Fourier coefficient and uniform theta bounds to obtain a reduced period
matrix through finitely many forward steps.
-/

import P.Periods.H.HermiteReductionOfPositiveForms
import P.Periods.W.WeightedThetaKernelEstimates
import P.Periods.T.ThetaNormsUnderPeriodReduction
import P.AdditionalResults.F.FourierCoefficientsOfThetaType

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem one_le_thetaChar_norm_bound (h : CellAssignment Ω) {t : ℝ} (k : ∀ a, ‖thetaChar Ω a‖ ≤ t) : 1 ≤ t := by
  have e := QuasiPeriodic.fourierCoeff_thetaChar_zero h 0
  have z : QuasiPeriodic.intVecToComplex (0 : Fin g → ℤ) = 0 := funext fun i => by simp [QuasiPeriodic.intVecToComplex]
  simp only [QuasiPeriodic.co, QuasiPeriodic.realVecToComplex_zero, z, zero_dotProduct, mul_zero, add_zero, neg_zero, QuasiPeriodic.ex_zero, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := QuasiPeriodic.ResidueVector 0) (f := fun x => thetaChar Ω (0, x))
    (by simp [QuasiPeriodic.volume_unitCube2]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, QuasiPeriodic.volume_unitCube2] using this

theorem exists_thetaChar_norm_bound (h : CellAssignment Ω) : ∃ t : ℝ, ∀ a, ‖thetaChar Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := exists_rationalPairAbove_of_posDef h.2
  simp only [← jets_none_eq_theta h.1, jets_eq_weightedTheta]
  exact ⟨_, fun a => k.monomial_growth_bound (exp_bound_option_coord none) a (m := 0) fun l => by
    simpa [imaginaryQuadForm] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem exists_reduced_theta_norm (h : CellAssignment Ω) : ∃ W, ReflTransGen ForwardStep Ω W ∧ CellAssignment W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    IsHermiteReduced (W.map im) ∧ ∀ c, ∃ a, ‖thetaChar W c‖ = ‖thetaChar Ω a‖ := by
  obtain ⟨U, hU⟩ := exists_reduced_conjugate h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := ForwardStep.rotate Ω _ u
  have n₁ := exists_theta_norm_unimodular h _ u
  have e : unimodularConj U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [unimodularConj, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.siegelProof h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := ForwardStep.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.siegelProof h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := exists_theta_norm_translate h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem exists_reduced_reachable (h : CellAssignment Ω) : ∃ W, IsSiegelReduced3 W ∧ ReflTransGen ForwardStep Ω W := by
  obtain ⟨t, ht⟩ := exists_thetaChar_norm_bound h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖thetaChar Ω a‖ ^ 4 ≤ 2 ^ k := fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := one_le_thetaChar_norm_bound h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, hWCondition, n⟩ := exists_reduced_theta_norm h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, hWCondition⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((ForwardStep.invert W i).siegelProof hW) fun c => by
      obtain ⟨a, ha⟩ := exists_theta_norm_sq_partial_inv hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), diag_im_pos2 hW i]
      have := hk b
      rw [show ‖thetaChar (partialInversion i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖thetaChar Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (thetaChar Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (ForwardStep.invert W i)).trans s'⟩

end PeriodLatticeRealization
