/- Reading edition
Uses entry bounds for scaled left inverses and valuation lower bounds for map defects to
derive the shift degree estimate from a matrix inequality.
-/

import P.NumberFields.E.EvaluationAndDegreeBoundImportsPart2
import P.NumberFields.F.FrobeniusLiftCompatibilityPart2
import P.NumberFields.L.LocalDefectUnderScalingPart2
import P.NumberFields.L.LocalDefectKernelCongruencePart2
import P.NumberFields.D.DegreeVanishesOnExtremesPart2
import P.Auxiliary.C.CoprimeShiftMatrixLeftInverse
import P.Auxiliary.L.LogarithmicPrimeFactorization

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace SlopeProof
open ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms

theorem natAbs_mul_le_pow {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem alpha_left_inverse_natAbs_le {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (LocalModels.alphaScaledLeftInverse α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold LocalModels.alphaScaledLeftInverse
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := natAbs_mul_le_pow hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem beta_left_inverse_natAbs_le {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (LocalModels.betaScaledLeftInverse α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold LocalModels.betaScaledLeftInverse
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := natAbs_mul_le_pow hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : LocalExpansionData) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem castMatrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (s * t) = intMatrixCast A.F s * intMatrixCast A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem int_matrix_cast_smul_one [DecidableEq ι] (q : ℤ) : intMatrixCast A.F (q • (1 : Matrix ι ι ℤ)) = (q : A.F) • 1 := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_map_scaled_left_inverse [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (intMatrixCast A.F l)).map (intMatrixCast A.F t) = S := by
  rw [SubmoduleModel.Sub.map_map2, ← castMatrix_mul, h, int_matrix_cast_smul_one,
    SubmoduleModel.Sub.map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, SubmoduleModel.Sub.map_one2]

theorem inf_endo_ker_eq_bot_of_injective [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F l) ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.comap_comap2, ← castMatrix_mul, h, int_matrix_cast_smul_one,
    SubmoduleModel.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, SubmoduleModel.Sub.comap_one, inf_bot_eq, SubmoduleModel.Sub.map_bot2]

theorem map_le_comap_ker_diff [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F l) ≤ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t - intMatrixCast A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [SubmoduleModel.Sub.map_le_iff_le_comap3, SubmoduleModel.Sub.comap_comap2, ← LocalDefectCongr.intMatrixCast_sub2, ← castMatrix_mul, Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show intMatrixCast A.F (0 : Matrix ι ι ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
    SubmoduleModel.Sub.comap_zero2]
  exact le_top

theorem padicVal_mul_dim_le_defect [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toEquivariantModel.Generated (S.map (intMatrixCast A.F l))) :
    padicValInt ℓ q * FiniteRankModel.size2 S ≤ (A.B.localMapDefect ℓ t (S.map (intMatrixCast A.F l))).toReal := by
  have hMapNeTop : A.B.localMapDefect ℓ t (S.map (intMatrixCast A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have hMapMapEq : (S.map (intMatrixCast A.F l)).map (intMatrixCast A.F s) = S := by
    simpa using map_map_scaled_left_inverse A one_ne_zero (by rw [hs, one_smul]) S
  have e := local_defect_congr_of_lift frobeniusLift_compat A ℓ t (q • s) (S.map (intMatrixCast A.F l)) (map_le_comap_ker_diff A h hs S)
  rw [e, local_defect_smul_of_lift frobeniusLift_compat A ℓ q s _ hq, hMapMapEq] at hMapNeTop ⊢
  rw [ENNReal.toReal_add (fun h' => hMapNeTop (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem dim_mul_log_le_torsion [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0) (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toEquivariantModel.Generated (S.map (intMatrixCast A.F l))) :
    FiniteRankModel.size2 S * Real.log |(q : ℝ)| ≤ A.B.tau2 t (S.map (intMatrixCast A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.localMapDefect ℓ t (S.map (intMatrixCast A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((hasSum_log_mul_padicValInt q).mul_left (FiniteRankModel.size2 S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padicVal_mul_dim_le_defect A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem mul_le_mul_sub_pred_mul (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem deg_map_le_of_scaled_inverse (hSlope : ArithmeticCore.NumberFields.BoxEstimates.Lengths.MatrixMapDegreeBound) {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1) (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)} (hS : A.B.toEquivariantModel.Generated S) :
    A.dg.deg (S.map (intMatrixCast A.F l)) ≤ A.dg.deg S - FiniteRankModel.size2 S * Real.log (c.natAbs : ℝ) + 2 * sizeLogCost (2 * e + 1) := by
  have hX : A.B.toEquivariantModel.Generated (S.map (intMatrixCast A.F l)) := SubmoduleModel.Generated.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := hSlope A t (S.map (intMatrixCast A.F l)) (c.natAbs ^ (e - 1)) hX (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [inf_endo_ker_eq_bot_of_injective A hq h, map_map_scaled_left_inverse A hq h, (deg_bot_top_zero A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := dim_mul_log_le_torsion A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at T
  have hm := mul_le_mul_sub_pred_mul e (L := FiniteRankModel.size2 S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [SubmoduleModel.Sub.eq_of_isEmpty S ⊥, FiniteRankModel.dim_bot]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end SlopeProof

open SlopeProof in
theorem coprime_eval_degree_bound_holds : ∀ (_ : ArithmeticCore.NumberFields.BoxEstimates.Lengths.MatrixMapDegreeBound), ShiftDegreeUpperBound := by
  intro hSlope A p e S hcop hS
  obtain ⟨s, hs⟩ := LocalModels.exists_leftInverse_shiftMatrix hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := deg_map_le_of_scaled_inverse A hSlope hc hs (LocalModels.alphaScaledLeftInverse_mul_shiftMatrix _ _ e)
      (alpha_left_inverse_natAbs_le le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := deg_map_le_of_scaled_inverse A hSlope hc hs (LocalModels.betaScaledLeftInverse_mul_shiftMatrix _ _ e)
      (beta_left_inverse_natAbs_le (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
