/- Reading edition
Expands quadratic theta jets as lattice sums, proves translation and norm bounds, and
factors normalized theta frame determinants into characteristic phases and a quadratic jet
determinant.
-/

import P.Periods.W.WeightedThetaSeriesAndTailEstimates
import P.AbelianHeights.S.SiegelThetaConstantsAndFrameDeterminants
import P.Periods.T.ThetaReductionAndPeriodCoordinates

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ}

def quadraticMonomial (t : Option (SymmetricIndex g)) (x : Fin g → ℝ) : ℂ :=
  t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def secondOrderJets (Ω : Matrix (Fin g) (Fin g) ℂ) (a : RealCoordinatePair (Fin g))
    (t : Option (SymmetricIndex g)) : ℂ :=
  twistedThetaValue Ω a (quadraticMonomial t)

noncomputable def secondOrderJetDeterminant (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (SymmetricIndex g) →
    RealCoordinatePair (Fin g)) : ℂ :=
  (of fun s t => secondOrderJets Ω (A s) t).det

noncomputable def characteristicPhase4 (b : BoundedCoordinatePair (Fin g) M) : ℂ :=
  expPiI (complexifyVector (boundedToRealPair b).1 ⬝ᵥ complexifyVector (boundedToRealPair b).2)

@[ext] structure FiniteThetaTransformation (g M : ℕ) where
  map : BoundedCoordinatePair (Fin g) M → BoundedCoordinatePair (Fin g) M
  phase : BoundedCoordinatePair (Fin g) M → ℂ
  surjective : Function.Surjective map
  phasePow : ∀ b, phase b ^ (4 * M ^ 2) = 1
  map_covers : ∀ χ, CoversQuarterClasses χ → CoversQuarterClasses (map ∘ χ)

namespace FiniteThetaTransformation

variable (s : FiniteThetaTransformation g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : BoundedCoordinatePair (Fin g) M) : ℂ :=
  s.phase b * thetaConstant M Ω (s.map b)

noncomputable def thetaProduct2 (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * thetaFrameDeterminant M Ω (s.map ∘ f)) ^ 4

def AffineCompatible (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ thetaConstant M Ω = c • s.null W ∧
  (fun f => thetaFrameDeterminant M Ω f ^ 4) = c ^ (4 * thetaFrameExponent g) • s.thetaProduct2 W

def IsBijectiveOnPeriods : Prop :=
  (∀ Ω, IsPeriodMatrix Ω → ∃ W, IsPeriodMatrix W ∧ s.AffineCompatible Ω W) ∧ ∀ W, IsPeriodMatrix W → ∃ Ω,
  IsPeriodMatrix Ω ∧ s.AffineCompatible Ω W

end FiniteThetaTransformation

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem direction_quadratic_admissible (t : Option (SymmetricIndex g)) : IsExpBounded2 (quadraticMonomial t) := by
  cases t with
  | none => exact exp_bound_option_coord (none : Option (Fin g))
  | some p =>
    intro x
    have h := isExpBounded_quadratic (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [quadraticMonomial, single_mulVec, complexifyVector, dotProduct, Function.update_apply] using h

theorem secondOrderJets_eq_tsum (a : RealCoordinatePair (Fin g)) (t : Option (SymmetricIndex g)) : secondOrderJets Ω a t =
    ∑' l, (t.elim 1 fun p => shiftedIndex3 a l p.1.1 * shiftedIndex3 a l p.1.2) * term Ω a l := by
  rw [secondOrderJets, weighted_theta_eq_tsum]
  refine tsum_congr fun l => ?_
  cases t <;> simp [quadraticMonomial, shiftedIndex3]

theorem secondOrderJets_none_eq_theta (h : Ω.IsSymm) (a : RealCoordinatePair (Fin g)) :
    secondOrderJets Ω a none = theta7 Ω a := by
  rw [secondOrderJets_eq_tsum, ← jets_none_eq_theta_char h, jets_eq_tsum]
  rfl

theorem quadratic_jet_add_lattice_point (a : RealCoordinatePair (Fin g)) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) (t : Option (SymmetricIndex g)) :
    secondOrderJets Ω (a + integerToRealPair l) t = expPiI ((l.1 ⬝ᵥ l.2 : ℤ) + symplecticPairing3 a
      (integerToRealPair l)) * secondOrderJets Ω a t := by
  rw [secondOrderJets_eq_tsum, secondOrderJets_eq_tsum, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => shiftedIndex3 a n p.1.1 * shiftedIndex3 a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : shiftedIndex3 (a + integerToRealPair l) n = shiftedIndex3 a (n + l.1) := by
    funext i; simp [shiftedIndex3, integerToRealPair]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + integerToRealPair l).1 i) ⬝ᵥ complexifyVector
    (a + integerToRealPair l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + symplecticPairing3 a (integerToRealPair l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ complexifyVector a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, symplecticPairing3, complexifyVector, integerToRealPair, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← exp_pi_i_add, ← add_assoc,
    exp_pi_i_add _ (2 * _),
    exp_pi_i_two_mul_int, mul_one, add_left_comm]

theorem norm_secondOrderJets_le {R : ℕ} (hR : R ≠ 0) (h : ImaginaryPartLowerBound (1 / R) Ω) (a : RealCoordinatePair (Fin g))
    (t : Option (SymmetricIndex g)) : ‖secondOrderJets Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : RationalPairAbove R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, imaginaryQuadForm] using h1
  have h2 := k.norm_le_exp_bound2 (direction_quadratic_admissible t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [secondOrderJets] using h2

theorem characteristicPhase_pow_eq_one (b : BoundedCoordinatePair (Fin g) M) : characteristicPhase4 b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [characteristicPhase4, expPiI, ← exp_nat_mul, ← exp_pi_i_two_mul_int (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)),
    expPiI]
  congr 1
  simp only [dotProduct, complexifyVector, boundedToRealPair]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem theta_constant_eq_phase_mul_jet_none (b : BoundedCoordinatePair (Fin g) M) :
    thetaConstant M Ω b = characteristicPhase4 b * jets2 Ω (boundedToRealPair b) none := by
  rw [jets_eq_tsum, thetaConstant, thetaSeries, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = shiftedIndex3 (boundedToRealPair b) l := by
    funext j; simp [shiftedIndex3, boundedToRealPair]
  simp only [e]
  rw [Option.elim_none, one_mul, characteristicPhase4, term, ← exp_pi_i_add, expPiI, mul_add, mul_add,
    add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, shiftedIndex3, complexifyVector, boundedToRealPair, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem thetaValue_eq_phase_mul_theta (h : Ω.IsSymm) (b : BoundedCoordinatePair (Fin g) M) :
    thetaConstant M Ω b = characteristicPhase4 b * theta7 Ω (boundedToRealPair b) := by
  rw [theta_constant_eq_phase_mul_jet_none, jets_none_eq_theta_char h]

private theorem secondJetValue_eq_phase_mul (h : IsPeriodMatrix Ω) (b : BoundedCoordinatePair (Fin g) M)
    (p : SymmetricIndex g) :
    normalizedThetaDerivative M Ω b p = characteristicPhase4 b * secondOrderJets Ω (boundedToRealPair b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ symmetricDirection p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [symmetricDirection, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((hasDerivAt_jets_none_matrix h.2 (symmetricDirection p) (boundedToRealPair b)).const_mul
    (characteristicPhase4 b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [normalizedThetaDerivative, theta_constant_eq_phase_mul_jet_none, h1, secondOrderJets_eq_tsum,
    Option.elim_some]
  field_simp

theorem frameValue_eq_prod_mul_det (h : IsPeriodMatrix Ω) (f : Frame g M) :
    thetaFrameDeterminant M Ω f = (∏ i, characteristicPhase4 (f i)) * secondOrderJetDeterminant Ω fun i =>
      boundedToRealPair (f i) := by
  rw [thetaFrameDeterminant, secondOrderJetDeterminant, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [thetaValue_eq_phase_mul_theta h.1, secondOrderJets_none_eq_theta h.1]
  | some p => simp [secondJetValue_eq_phase_mul h]

end Reduction24

end
