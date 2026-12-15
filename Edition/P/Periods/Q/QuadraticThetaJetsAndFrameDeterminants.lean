/- Reading edition
Expands quadratic theta jets, proves their translation law and norm bound, and factors
theta constants, normalized derivatives and frame determinants using roots of unity.
-/

import P.Periods.T.ThetaFramesAndCharacteristicTransforms
import P.Periods.W.WeightedThetaKernelEstimates
import P.Periods.T.ThetaJetAnalyticityAndDerivatives

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem direction_quadratic_admissible (t : Option (SymmetricIndex g)) : IsExpBounded2 (quadraticMonomial t) := by
  cases t with
  | none => exact exp_bound_option_coord (none : Option (Fin g))
  | some p =>
    intro x
    have h := exp_bound_quadratic_form (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [quadraticMonomial, single_mulVec, hcLe2, dotProduct, Function.update_apply] using h

theorem quadratic_jet_eq_tsum (a : V (Fin g)) (t : Option (SymmetricIndex g)) : quadraticThetaJet Ω a t =
    ∑' l, (t.elim 1 fun p => characteristicShift a l p.1.1 * characteristicShift a l p.1.2) * term Ω a l := by
  rw [quadraticThetaJet, weightedThetaConstant_eq_tsum]
  refine tsum_congr fun l => ?_
  cases t <;> simp [quadraticMonomial, characteristicShift]

theorem quadratic_jet_none_eq_theta_char (h : Ω.IsSymm) (a : V (Fin g)) : quadraticThetaJet Ω a none = thetaChar Ω a := by
  rw [quadratic_jet_eq_tsum, ← jets_none_eq_theta h, jet_eq_truncatedFamily_split]
  rfl

theorem quadratic_jet_add_lattice (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (t : Option (SymmetricIndex g)) :
    quadraticThetaJet Ω (a + localShiftPoint l) t = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (localShiftPoint l)) * quadraticThetaJet Ω a t := by
  rw [quadratic_jet_eq_tsum, quadratic_jet_eq_tsum, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => characteristicShift a n p.1.1 * characteristicShift a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : characteristicShift (a + localShiftPoint l) n = characteristicShift a (n + l.1) := by
    funext i; simp [characteristicShift, localShiftPoint]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + localShiftPoint l).1 i) ⬝ᵥ hcLe2 (a + localShiftPoint l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (localShiftPoint l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ hcLe2 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, hcLe2, localShiftPoint, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← ex_add2, ← add_assoc, ex_add2 _ (2 * _),
    ex_two_mul_int, mul_one, add_left_comm]

theorem norm_quadratic_jet_le {R : ℕ} (hR : R ≠ 0) (h : ImaginaryPartLowerBound (1 / R) Ω) (a : V (Fin g))
    (t : Option (SymmetricIndex g)) : ‖quadraticThetaJet Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : RationalPairAbove R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, imaginaryQuadForm] using h1
  have h2 := k.monomial_growth_bound (direction_quadratic_admissible t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [quadraticThetaJet] using h2

theorem theta_phase_pow_eq_one2 (b : LayeredIndex (Fin g) M) : thetaCharacteristicPhase b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [thetaCharacteristicPhase, ex, ← exp_nat_mul, ← ex_two_mul_int (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)), ex]
  congr 1
  simp only [dotProduct, hcLe2, point2]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem theta_constant_eq_phase_mul_jet (b : LayeredIndex (Fin g) M) :
    thetaConstant M Ω b = thetaCharacteristicPhase b * jets Ω (point2 b) none := by
  rw [jet_eq_truncatedFamily_split, thetaConstant, thetaSeries, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = characteristicShift (point2 b) l := by
    funext j; simp [characteristicShift, point2]
  simp only [e]
  rw [Option.elim_none, one_mul, thetaCharacteristicPhase, term, ← ex_add2, ex, mul_add, mul_add, add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, characteristicShift, hcLe2, point2, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem theta_constant_eq_phase_mul_char (h : Ω.IsSymm) (b : LayeredIndex (Fin g) M) :
    thetaConstant M Ω b = thetaCharacteristicPhase b * thetaChar Ω (point2 b) := by
  rw [theta_constant_eq_phase_mul_jet, jets_none_eq_theta h]

private theorem normalized_deriv_eq_phase_mul_jet (h : CellAssignment Ω) (b : LayeredIndex (Fin g) M) (p : SymmetricIndex g) :
    normalizedThetaDerivative M Ω b p = thetaCharacteristicPhase b * quadraticThetaJet Ω (point2 b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ symmetricDirection p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [symmetricDirection, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((hasDerivAt_theta_period_direction h.2 (symmetricDirection p) (point2 b)).const_mul (thetaCharacteristicPhase b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [normalizedThetaDerivative, theta_constant_eq_phase_mul_jet, h1, quadratic_jet_eq_tsum, Option.elim_some]
  field_simp

theorem frame_det_eq_phase_prod_mul_jet_det (h : CellAssignment Ω) (f : Frame g M) :
    thetaFrameDeterminant M Ω f = (∏ i, thetaCharacteristicPhase (f i)) * quadraticThetaJetDeterminant Ω fun i => point2 (f i) := by
  rw [thetaFrameDeterminant, quadraticThetaJetDeterminant, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [theta_constant_eq_phase_mul_char h.1, quadratic_jet_none_eq_theta_char h.1]
  | some p => simp [normalized_deriv_eq_phase_mul_jet h]

end PeriodLatticeRealization
