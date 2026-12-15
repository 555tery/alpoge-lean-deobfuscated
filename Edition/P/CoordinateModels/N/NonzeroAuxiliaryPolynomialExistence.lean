/- Reading edition
Shows that, for a uniform shift and every level, some depth exists such that whenever T is
at least (m+1)(m+2), the auxiliary polynomial space contains a nonzero element in every
large characteristic.
-/

module
public import P.CoordinateModels.L.LocalJetsAndAuxiliaryPolynomialSpaces
public import Q.AdditionalResults.A.AuxiliaryPolynomialConstruction
public import Q.AdditionalResults.P.PoleOrderFiltrationEstimate
import P.CoordinateModels.S.SectorMatrixVanishingOrder

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

theorem exists_nonzero_auxiliary_poly : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ hasSizeBound p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := WittAuxiliary.exists_nonzero_auxiliary_poly 2 3
  refine ⟨c + 2, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ K _ _ _ r T hr hT => ?_⟩
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (SectorVanishing.sectorMatrix (WittVector p K))
  obtain ⟨Q, rfl⟩ := SectorVanishing.exists_rename_eq_of_supported hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hTPowNonneg : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), mem_auxiliary_space_iff.2 ⟨fun i => mem_weightAtMost_iff.2 fun a ha => ?_, ?_⟩⟩
  ·
    have hUpZero := hP.up 0 i
    rw [show SectorVanishing.sectorMatrix (WittVector p K) 0 = 1 from rfl, WittAuxiliary.arithmeticAction_one_apply,
        WittAuxiliary.ev_witt_variables] at hUpZero
    have hinj : Function.Injective fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hUpZero _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [SectorVanishing.indexWeight_indicator_single, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  ·
    intro v e he hLift
    refine mem_vanishingConditions_iff.2 fun I a ha => ?_
    have h := SectorVanishing.vanishing_order_le_exponent hP v (Nat.not_dvd_of_pos_of_lt he (hLift.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hTPowNonneg (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change _ ≤ _
    rw [SectorVanishing.indexWeight_constantDepth, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end AuxiliaryTheory.CoordinateModels.WittPolynomials
