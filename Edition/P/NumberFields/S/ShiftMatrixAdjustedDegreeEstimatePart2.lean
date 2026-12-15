/- Reading edition
Combines shift matrix factorization, invariance of local height, and a valuation sum for a
scaled left inverse to bound the adjusted degree of the shifted submodule.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart2
import P.NumberFields.S.SupportValuationEvaluationDefectPart3
import P.NumberFields.L.LocalDefectUnderScalingPart2
import P.NumberFields.F.FrobeniusLiftCompatibilityPart2
import P.NumberFields.D.DegreeVanishesOnExtremesPart2
import P.Auxiliary.L.LogarithmicPrimeFactorization

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace ShiftDegreeReduction
open SubmoduleModel SubmoduleModel.Sub ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms

variable (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem op_mono (t : Matrix κ ι A.CoordPolynomial) {X Y : (A.bracket2 ℓ).T.toSubmoduleModel.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem univariateOver_mul (s : Matrix μ κ A.CoordPolynomial) (t : Matrix κ ι A.CoordPolynomial) : toFieldMatrix (s * t) = toFieldMatrix s * toFieldMatrix t :=
  Matrix.map_mul (f := algebraMap A.CoordPolynomial A.F)

omit [Fintype ι] in
theorem univariate_over_one [DecidableEq ι] : toFieldMatrix (1 : Matrix ι ι A.CoordPolynomial) = 1 := by
  ext i j
  simp only [toFieldMatrix, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem univariateOver_smul_one [DecidableEq ι] (c : A.CoordPolynomial) :
    toFieldMatrix (c • (1 : Matrix ι ι A.CoordPolynomial)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [toFieldMatrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem univariateOver_intMatrixCast3 (t : Matrix κ ι ℤ) : toFieldMatrix (intMatrixCast (𝓞 A.F) t) = intMatrixCast A.F t := by
  ext i j
  simp [toFieldMatrix, intMatrixCast]

theorem op_one2 [DecidableEq ι] (X : (A.bracket2 ℓ).T.toSubmoduleModel.Sub ι) : A.B.op ℓ (1 : Matrix ι ι A.CoordPolynomial) X = X := by
  have e := A.B.op_intMatrix ℓ (1 : Matrix ι ι ℤ) X
  rwa [show intMatrixCast (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    SubmoduleModel.Sub.map_one2] at e

theorem frobenius_lift_map_of_left_inverse [DecidableEq ι] {t t' : Matrix ι ι A.CoordPolynomial} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.placeImage ℓ (S.map (toFieldMatrix t)) = A.B.op ℓ t (A.B.placeImage ℓ S) := by
  refine le_antisymm ?_ (A.B.op_sub ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.placeImage ℓ (S.map (toFieldMatrix t)) = A.B.op ℓ t (A.B.op ℓ t' (A.B.placeImage ℓ (S.map (toFieldMatrix t)))) := by
        rw [← A.B.op_mul, h', op_one2]
    _ ≤ A.B.op ℓ t (A.B.placeImage ℓ ((S.map (toFieldMatrix t)).map (toFieldMatrix t'))) := op_mono A ℓ t (A.B.op_sub ℓ t' _)
    _ = A.B.op ℓ t (A.B.placeImage ℓ S) := by
        rw [SubmoduleModel.Sub.map_map2, ← univariateOver_mul, h, univariate_over_one, SubmoduleModel.Sub.map_one2]

theorem standard_shift_eq_int_matrix_cast (e : ℕ) : LocalModels.shiftMatrix (1 : A.CoordPolynomial) 0 e = intMatrixCast (𝓞 A.F) (LocalModels.shiftMatrix (1 : ℤ) 0 e) := by
  ext i j
  simp only [LocalModels.shiftMatrix, intMatrixCast, Matrix.map_apply]
  split_ifs <;> simp

theorem standard_shift_has_int_left_inverse (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ, r * LocalModels.shiftMatrix (1 : ℤ) 0 e = 1 :=
  LocalModels.exists_leftInverse_shiftMatrix isCoprime_one_left e

theorem frobenius_lift_map_standard_shift (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.placeImage ℓ (Y.map (toFieldMatrix (LocalModels.shiftMatrix (1 : A.CoordPolynomial) 0 e))) = (A.B.placeImage ℓ Y).map (LocalModels.shiftMatrix (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := standard_shift_has_int_left_inverse e
  rw [standard_shift_eq_int_matrix_cast, univariateOver_intMatrixCast3]
  exact ArithmeticCore.NumberFields.BoxEstimates.Inputs3.LocalEvalDefectLowerBound.lift_map_eq_map_of_left_inverse A ℓ hr Y

theorem exists_triangular_factorization (hM : EvalShiftChangeOfBasis) {s Q : A.CoordPolynomial} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.CoordPolynomial) (w w' : Matrix (Fin e) (Fin e) A.CoordPolynomial),
      u' * u = 1 ∧ w' * w = 1 ∧ LocalModels.shiftMatrix Q (-s) e = u' * (LocalModels.shiftMatrix (1 : A.CoordPolynomial) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.CoordPolynomial s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem frobenius_lift_map_coprime_shift (hM : EvalShiftChangeOfBasis) {s Q : A.CoordPolynomial} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.placeImage ℓ (S.map (toFieldMatrix (LocalModels.shiftMatrix Q (-s) e))) = A.B.op ℓ (LocalModels.shiftMatrix Q (-s) e) (A.B.placeImage ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := exists_triangular_factorization A hM hc e
  rw [hl, univariateOver_mul, univariateOver_mul, ← SubmoduleModel.Sub.map_map2, ← SubmoduleModel.Sub.map_map2,
    frobenius_lift_map_of_left_inverse A ℓ (mul_eq_one_comm.1 hu), frobenius_lift_map_standard_shift, frobenius_lift_map_of_left_inverse A ℓ hw,
    ← A.B.op_intMatrix, ← standard_shift_eq_int_matrix_cast, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]

theorem local_height_map_coprime_shift (hM : EvalShiftChangeOfBasis) (hL : ModelOperatorLaws A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.IsStableUnderIntegers q n) {s Q : A.CoordPolynomial} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.localHeight q (S.map (toFieldMatrix (LocalModels.shiftMatrix Q (-s) e))) n = A.B.localHeight q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := exists_triangular_factorization A hM hc e
  obtain ⟨r, hr⟩ := standard_shift_has_int_left_inverse e
  rw [hl, univariateOver_mul, univariateOver_mul, ← SubmoduleModel.Sub.map_map2, ← SubmoduleModel.Sub.map_map2,
    hL.map_sub_of_mul_eq_one q u' u _ n (mul_eq_one_comm.1 hu) hn, ArithmeticModel2.localHeight, frobenius_lift_map_standard_shift,
    Closed2.heightAt_map_invertible hr (A.B.pure2 q _).1 n.pt.2, ← ArithmeticModel2.localHeight, hL.map_sub_of_mul_eq_one q w w' S n hw hn]


omit [Fintype ι] in
theorem intMatrixCast_smul_one [DecidableEq ι] (c : ℤ) :
    intMatrixCast (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.CoordPolynomial) • (1 : Matrix ι ι A.CoordPolynomial) := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_map_of_mul_eq_smul_one {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.CoordPolynomial} {r : Matrix (Fin e) (Fin (e + 1)) A.CoordPolynomial} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.CoordPolynomial) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (toFieldMatrix l)).map (toFieldMatrix r) = S := by
  have hu : IsUnit ((((Q : A.CoordPolynomial) ^ e : A.CoordPolynomial) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [SubmoduleModel.Sub.map_map2, ← univariateOver_mul, hr, univariateOver_smul_one, SubmoduleModel.Sub.map_smul_of_isUnit hu, SubmoduleModel.Sub.map_one2]

theorem inf_endo_ker_eq_bot_of_injective {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.CoordPolynomial} {r : Matrix (Fin e) (Fin (e + 1)) A.CoordPolynomial}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.CoordPolynomial) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (toFieldMatrix l) ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.CoordPolynomial) ^ e : A.CoordPolynomial) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.comap_comap2, ← univariateOver_mul, hr, univariateOver_smul_one,
    SubmoduleModel.Sub.comap_smul_of_isUnit hu, SubmoduleModel.Sub.comap_one, inf_bot_eq, SubmoduleModel.Sub.map_bot2]

theorem shift_inverse_defect_eq_val_mul_dim (hM : EvalShiftChangeOfBasis) {s : A.CoordPolynomial} {Q : ℕ} (hQ : 0 < Q) (hc : IsCoprime s (Q : A.CoordPolynomial)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.CoordPolynomial} (hr : r * LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e = (Q : A.CoordPolynomial) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.opDefect ℓ r (S.map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * FiniteRankModel.size2 S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := LocalDefectSmul.rel_map_lift_shift A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (frobeniusLift_compat A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [SubmoduleModel.Sub.map_one2, show intMatrixCast A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, SubmoduleModel.Sub.map_one2] at hk
  rw [ArithmeticModel2.opDefect, map_map_of_mul_eq_smul_one A hQ hr, frobenius_lift_map_coprime_shift A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.CoordPolynomial) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.CoordPolynomial) by push_cast; rfl, ← intMatrixCast_smul_one, A.B.op_intMatrix,
    A.B.shiftOverlap ℓ _ (A.B.pure2 ℓ S).1.1 _ hq]
  exact hk

def primesUpTo2 (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime

theorem sum_log_mul_valuation_pow {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primesUpTo2 Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (hasSum_log_mul_padicValInt ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp

theorem logHouse_monomial_le2 {s : A.CoordPolynomial} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.CoordPolynomial}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.CoordPolynomial) ^ (e - 1 - a)) : logHouse x ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have hOneLeQ6 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ hOneLeQ6) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.CoordPolynomial) ^ (e - 1 - a) : A.CoordPolynomial) : A.F) = ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤ (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc logHouse x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _

theorem dim_le_card_index (S : A.M.Sub ι) : FiniteRankModel.size2 S ≤ Fintype.card ι := by
  have h := FiniteRankModel.dim_strictMono.monotone (le_top : S ≤ ⊤)
  rwa [FiniteRankModel.dim_top, A.mass2, mul_one] at h

end ShiftDegreeReduction

open ShiftDegreeReduction in
theorem shift_degree_reduction : ShiftDegreeReduction := by
  intro hM hD A q n s Q e S hSubspace hn hQ hc hs hS
  obtain ⟨r, hr, hRSpec⟩ := hD A.CoordPolynomial s (Q : A.CoordPolynomial) e
  have hOneLeQ6 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hOneLeQ6)
  obtain ⟨-, K⟩ := hSubspace.2 r (S.map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e))) _ (primesUpTo2 Q)
    (SubmoduleModel.Generated.map _ hS) hc0 fun k i => logHouse_monomial_le2 A hQ hs (hRSpec k i)
  have hsum : ∑ ℓ ∈ primesUpTo2 Q, Real.log ℓ *
      (A.B.opDefect ℓ r (S.map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e)))).toReal = e * Real.log Q * FiniteRankModel.size2 S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.opDefect ℓ r (S.map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * FiniteRankModel.size2 S := fun ℓ => by
      rw [shift_inverse_defect_eq_val_mul_dim A ℓ hM hQ hc hr, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, sum_log_mul_valuation_pow hQ]
  rw [inf_endo_ker_eq_bot_of_injective A hQ hr, map_map_of_mul_eq_smul_one A hQ hr, (ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms.deg_bot_top_zero A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold degreeWithLocalHeight degreeMapError
  rw [local_height_map_coprime_shift A hM hSubspace.1 hn hc]
  have hlg := dim_le_card_index A S
  rw [Fintype.card_fin] at hlg
  have hDimNonneg := FiniteRankModel.dim_nonneg S
  have hσ : 0 ≤ degreeErrorConstant2 A.F := by unfold degreeErrorConstant2; positivity
  have hLogQNonneg := Real.log_nonneg hOneLeQ6
  have hmid : FiniteRankModel.size2 S * Real.log Q ≤ e * Real.log Q * FiniteRankModel.size2 S - FiniteRankModel.size2 S * (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : FiniteRankModel.size2 S = 0 := le_antisymm (by simpa using hlg) hDimNonneg
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : FiniteRankModel.size2 S * degreeErrorConstant2 A.F ≤ e * degreeErrorConstant2 A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
