/- Reading edition
Appends a scaled identity matrix to derive the volume degree estimate and specializes the
section degree bound to an empty set of primes.
-/

import P.NumberFields.V.VolumeAxiomReductionsCombined
import P.NumberFields.A.ArithmeticSectionDegreeStatements
import P.NumberFields.Z.ZeroEvaluationAndFiberBoundFramework

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates Matrix

namespace MatrixMapDegreeBound

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem proj_left_mul_from_rows_smul_one (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    projLeft κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [mul_apply, projLeft]

theorem proj_right_mul_from_rows_smul_one (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) =
        c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

omit [Fintype ι] [Fintype κ] in
theorem nat_abs_from_rows_smul_one_le [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ}
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [one_apply]
    split_ifs <;> simp

theorem inf_ker_le_ker_augmented_sub_incl (A : LocalExpansionData) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ) ≤
      SubmoduleModel.Sub.comap2 (intMatrixCast A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - intMatrixCast A.F (c • inclRight κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : act2 A.M.W (intMatrixCast A.F t) x = 0 := (Submodule.mem_bot A.F).1 (SubmoduleModel.Sub.mem_comap2.1 hx.2)
  refine SubmoduleModel.Sub.mem_comap2.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [arithmeticAction_sub_apply, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [arithmeticAction_apply, Pi.zero_apply, intMatrixCast, Matrix.map_apply] at this
    simpa [arithmeticAction_apply, intMatrixCast, inclRight] using this
  · simp only [arithmeticAction_apply, intMatrixCast, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [inclRight, one_apply]

end MatrixMapDegreeBound

open MatrixMapDegreeBound in
theorem volume_degree_bound_of_matrix_bounds (mul : VolumeAxioms.VolumeMul) (commutant_bound_of_pow_sub :
    VolumeAxioms.VolumeBoundOfLeftInv) (proj : VolumeAxioms.VolumeProjBound)
    (smul : VolumeAxioms.VolumeSmulIncl) (congr : VolumeAxioms.VolumeCongr) : MatrixMapDegreeBound := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change VolumeAxioms.mapDegreeDefect3 A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have hInfProperty : A.B.toEquivariantModel.Generated (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) :=
    SubmoduleModel.Generated.inf hS (SubmoduleModel.Generated.comap _ (SubmoduleModel.Generated.bot κ))
  have hmul := mul A (projLeft κ ι) g S hS
  rw [proj_left_mul_from_rows_smul_one, congr A g ((q : ℤ) • inclRight κ ι) _ (inf_ker_le_ker_augmented_sub_incl A t _ S),
      smul A _ _ hInfProperty hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have hCompat := commutant_bound_of_pow_sub A g (fromCols 0 1) (q : ℤ) q S hS hq' (proj_right_mul_from_rows_smul_one t _)
      (nat_abs_from_rows_smul_one_le ht)
  have hMappedProjection := proj A (S.map (intMatrixCast A.F g)) (SubmoduleModel.Generated.map _ hS)
  have hrows := MatrixAndDegreeTheory.rowLogCost_le_sizeLogCost (g := g) fun _ =>
      ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := MatrixAndDegreeTheory.mul_log_le_size_log_cost (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := MatrixAndDegreeTheory.mul_log_two_le_size_log_cost (Fintype.card (κ ⊕ ι))
  rw [FiniteRankModel.dim_eq_map_add_ker (intMatrixCast A.F t) S, add_mul] at hCompat
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open ArithmeticCore.NumberFields

namespace SectionDegreeLowerBound

theorem log_two_mul_height_radius_nonneg (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end SectionDegreeLowerBound

theorem section_degree_bound_of_empty_primes (indicatorWeight :
    GenericFiberDegreeEstimates.SectionDegreeWithDefectsLowerBound) : SectionDegreeLowerBound := by
  intro A k E e he hR
  have h := indicatorWeight A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := SectionDegreeLowerBound.log_two_mul_height_radius_nonneg E.H E.degree2 hR
  have hsq : 0 ≤ (E.degree2 : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end
