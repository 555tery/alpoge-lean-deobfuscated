/- Reading edition
Derives auxiliary polynomials for Witt matrices from a weighted mass gap and specializes
the construction to three matrices of size two over infinite fields.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialCriteria
import P.CoordinateModels.S.SectorMatrixVanishingOrder

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.LocalCertificateExistence.Induction2
open ArithmeticCore.E.LocalCertificateExistence

open WittAuxiliary WittAuxiliary.AuxPolyConstruction in
theorem matrix_auxiliary_of_mass_gap : MatrixAuxiliaryOfMassGap := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_solution_of_mass_lt (A := WittMultiIndex n m) (C := Option (Fin q) × Constraint2 p n m l c T)
    (k := k) (fun a => a.wt (linearSlotWeight p)) (fun cc => level2 p n m l c T cc.2) hx0 hx1
    (by rw [tsum_constraint_weights]; simpa [mass2] using hx)
    (fun cc a' => constraintMatrix p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => constraint_weight_le_of_ne_zero _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * constraintMatrix p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * constraintMatrix p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨doubleCoverPoly u, doubleCoverPoly_ne_zero hu0, doubleCoverPoly_supported u, ?_, fun b i => upper_bound_of_constraints (hsome b) i,
    fun b e i0 i => chart_eval_slot_weight_ge (B' b) e i0 i (weighted_order_of_constraints_eq_zero (hsome b) i),
    fun b e i0 => pole_bound_of_constraints (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exists_copyIndex_of_supported (doubleCoverPoly_supported u) hd
  have affine_height_linear_forms_le_add_const : ∀ i, a.wt (copyWeight p i) ≤ (l + c) * T := fun i => by
    have := upper_bound_of_constraints hnone i (copyIndex a) (by rwa [arithmeticAction_one_apply, ev_witt_variables])
    rwa [weight_copyIndex] at this
  rw [weight_copyIndex, wt_slotVectorWeight_eq_sum]
  calc ∑ i, a.wt (copyWeight p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => affine_height_linear_forms_le_add_const i
    _ = n * ((l + c) * T) := by simp

open AuxiliaryTheory.CoordinateModels.WittPolynomials in
theorem size_bounded_of_matrix_auxiliary : SizeBoundedOfMatrixAuxiliary := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (SectorVanishing.sectorMatrix (WittVector p K))
  obtain ⟨Q, rfl⟩ := SectorVanishing.exists_rename_eq_of_supported hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hTPowNonneg : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), mem_auxiliary_space_iff.2 ⟨fun i => mem_weightAtMost_iff.2 fun a ha => ?_, ?_⟩⟩
  · have affine_height_linear_forms_le_add_const := hP.up 0 i
    rw [show SectorVanishing.sectorMatrix (WittVector p K) 0 = 1 from rfl, WittAuxiliary.arithmeticAction_one_apply, WittAuxiliary.ev_witt_variables] at affine_height_linear_forms_le_add_const
    have hinj : Function.Injective fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := affine_height_linear_forms_le_add_const _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [SectorVanishing.indexWeight_indicator_single, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he hMem
    refine mem_vanishingConditions_iff.2 fun I a ha => ?_
    have h := SectorVanishing.vanishing_order_le_exponent hP v (Nat.not_dvd_of_pos_of_lt he (hMem.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hTPowNonneg (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [SectorVanishing.indexWeight_constantDepth, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end ArithmeticCore.E.LocalCertificateExistence.Induction2
