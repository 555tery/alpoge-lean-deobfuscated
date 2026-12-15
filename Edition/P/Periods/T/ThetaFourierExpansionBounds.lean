/- Reading edition
Establishes bounded Fourier expansions for scaled theta terms, transformed theta constants
and scaled frame forms using finite-order phase factors.
-/

import P.Periods.Q.QuadraticThetaJetsAndFrameDeterminants
import P.Periods.W.WeightedThetaFourierExpansions
import P.AdditionalResults.B.BoundedFourierExpansionArithmetic

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 HeightConstants

variable {g M : ℕ}

theorem exists_scaled_theta_fourier_bound (b : LayeredIndex (Fin g) M) (t : Option (SymmetricIndex g)) :
    ∃ B, HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} B fun ξ => M ^ 2 * quadraticThetaJet (periodMatrixOfCoords M ξ) (point2 b) t := by
  have key := hasBoundedFourierExpansion_weightedThetaSum (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => characteristicShift (point2 b) l q.1.1 * characteristicShift (point2 b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact ⟨_, key.congr fun ξ _ => by simp only [quadratic_jet_eq_tsum, mul_assoc, tsum_mul_left]⟩
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (summable_monomial_mul_term h.2 (point2 b) []).of_norm
    | some q => simpa using (summable_monomial_mul_term h.2 (point2 b) [q.1.1, q.1.2]).of_norm

private theorem isOfFinOrder_thetaCharacteristicPhase (hM : M ≠ 0) (b : LayeredIndex (Fin g) M) : IsOfFinOrder (thetaCharacteristicPhase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, theta_phase_pow_eq_one2 b⟩

private theorem CharacteristicPermutation.isOfFinOrder_phase (hM : M ≠ 0) (s : CharacteristicPermutation g M) (b : LayeredIndex (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.hPhasePow b⟩

theorem CharacteristicPermutation.hasBoundedFourierExpansion_null (hM : M ≠ 0) (s : CharacteristicPermutation g M) (b : LayeredIndex (Fin g) M) :
    ∃ B, HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} B fun ξ => s.null (periodMatrixOfCoords M ξ) b := by
  refine ⟨_, (((bounded_theta_coordinate_expansion g M (s.map b) none).root_of_unity_mul (isOfFinOrder_thetaCharacteristicPhase hM (s.map b))).root_of_unity_mul
    (s.isOfFinOrder_phase hM b)).congr fun ξ hξ => ?_⟩
  rw [CharacteristicPermutation.null, theta_constant_eq_phase_mul_char hξ.1, jets_none_eq_theta hξ.1, Option.elim_none, one_mul]

theorem CharacteristicPermutation.hasBoundedFourierExpansion_frame (hM : M ≠ 0) (s : CharacteristicPermutation g M) (f : Frame g M) :
    ∃ B, HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} B fun ξ =>
      M ^ (8 * Fintype.card (Option (SymmetricIndex g))) * s.tripleForm (periodMatrixOfCoords M ξ) f := by
  choose B hB using fun q : Option (SymmetricIndex g) × Option (SymmetricIndex g) =>
    exists_scaled_theta_fourier_bound (s.map (f q.1)) q.2
  obtain ⟨C, hC⟩ := Finite.exists_le B
  have hDetAux4 := HasBoundedFourierExpansion.det (F := fun ξ => of fun i j => M ^ 2 * quadraticThetaJet (periodMatrixOfCoords M ξ) (point2 (s.map (f i))) j)
    fun i j => (hB (i, j)).mono (hC _)
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => s.isOfFinOrder_phase hM _
  have h2 : IsOfFinOrder (∏ i, thetaCharacteristicPhase (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => isOfFinOrder_thetaCharacteristicPhase hM _
  refine ⟨_, (((hDetAux4.root_of_unity_mul h2).root_of_unity_mul h1).pow 4).congr fun ξ hξ => ?_⟩
  have e : (of fun i j => (M : ℂ) ^ 2 * quadraticThetaJet (periodMatrixOfCoords M ξ) (point2 (s.map (f i))) j) =
      (M : ℂ) ^ 2 • of fun i j => quadraticThetaJet (periodMatrixOfCoords M ξ) (point2 (s.map (f i))) j := rfl
  rw [e, det_smul, CharacteristicPermutation.tripleForm, frame_det_eq_phase_prod_mul_jet_det hξ, quadraticThetaJetDeterminant]
  simp only [Function.comp]
  ring

end PeriodLatticeRealization
