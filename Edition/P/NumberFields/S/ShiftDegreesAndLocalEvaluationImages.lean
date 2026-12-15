/- Reading edition
Establishes the adjusted degree bound for shifts and uses scalar invariance under
multiplication by integers coprime to the local prime to control evaluation images.
-/

import P.NumberFields.J.JetExtensionArithmeticFramework
import P.NumberFields.S.SupportValuationEvaluationDefect
import P.NumberFields.V.VolumeAxiomReductionsCombined
import P.NumberFields.F.FrobeniusLiftCompatibilityMirror
import P.Auxiliary.L.LogarithmicPrimeFactorization

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace ShiftDegreeReduction
open SubmoduleModel SubmoduleModel.Sub ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

variable (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem op_mono (t : Matrix κ ι A.CoordPolynomial) {X Y : (A.bracket2 ℓ).T.toSubmoduleModel.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem univariateOver_mul (s : Matrix μ κ A.CoordPolynomial) (t : Matrix κ ι A.CoordPolynomial) : toFieldMatrix (s * t) =
    toFieldMatrix s * toFieldMatrix t :=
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

theorem op_one2 [DecidableEq ι] (X : (A.bracket2 ℓ).T.toSubmoduleModel.Sub ι) :
    A.B.op ℓ (1 : Matrix ι ι A.CoordPolynomial) X = X := by
  have e := A.B.op_intMatrix ℓ (1 : Matrix ι ι ℤ) X
  rwa [show intMatrixCast (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    SubmoduleModel.Sub.map_one2] at e

theorem frobenius_lift_map_of_left_inverse [DecidableEq ι] {t t' : Matrix ι ι A.CoordPolynomial} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.placeImage ℓ (S.map (toFieldMatrix t)) = A.B.op ℓ t (A.B.placeImage ℓ S) := by
  refine le_antisymm ?_ (A.B.op_sub ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.placeImage ℓ (S.map (toFieldMatrix t)) = A.B.op ℓ t
        (A.B.op ℓ t' (A.B.placeImage ℓ (S.map (toFieldMatrix t)))) := by
        rw [← A.B.op_mul, h', op_one2]
    _ ≤ A.B.op ℓ t (A.B.placeImage ℓ ((S.map (toFieldMatrix t)).map (toFieldMatrix t'))) :=
        op_mono A ℓ t (A.B.op_sub ℓ t' _)
    _ = A.B.op ℓ t (A.B.placeImage ℓ S) := by
        rw [SubmoduleModel.Sub.map_map2, ← univariateOver_mul, h, univariate_over_one, SubmoduleModel.Sub.map_one2]

theorem standard_shift_eq_int_matrix_cast (e : ℕ) : LocalModels.shiftMatrix (1 : A.CoordPolynomial) 0 e =
    intMatrixCast (𝓞 A.F) (LocalModels.shiftMatrix (1 : ℤ) 0 e) := by
  ext i j
  simp only [LocalModels.shiftMatrix, intMatrixCast, Matrix.map_apply]
  split_ifs <;> simp

theorem standard_shift_has_int_left_inverse (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ,
    r * LocalModels.shiftMatrix (1 : ℤ) 0 e = 1 :=
  LocalModels.exists_leftInverse_shiftMatrix isCoprime_one_left e

theorem frobenius_lift_map_standard_shift (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.placeImage ℓ (Y.map (toFieldMatrix (LocalModels.shiftMatrix (1 : A.CoordPolynomial) 0 e))) =
        (A.B.placeImage ℓ Y).map (LocalModels.shiftMatrix (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := standard_shift_has_int_left_inverse e
  rw [standard_shift_eq_int_matrix_cast, univariateOver_intMatrixCast3]
  exact ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary.LocalEvalDefectLowerBound.lift_map_eq_map_of_left_inverse A ℓ hr Y

theorem exists_triangular_factorization (hM : EvalShiftChangeOfBasis) {s Q : A.CoordPolynomial} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.CoordPolynomial) (w w' : Matrix (Fin e) (Fin e) A.CoordPolynomial),
      u' * u = 1 ∧ w' * w = 1 ∧ LocalModels.shiftMatrix Q (-s) e = u' * (LocalModels.shiftMatrix (1 : A.CoordPolynomial) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.CoordPolynomial s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem frobenius_lift_map_coprime_shift (hM : EvalShiftChangeOfBasis) {s Q : A.CoordPolynomial} (hc : IsCoprime s Q) (e : ℕ)
    (S : A.M.Sub (Fin e)) :
    A.B.placeImage ℓ (S.map (toFieldMatrix (LocalModels.shiftMatrix Q (-s) e))) =
        A.B.op ℓ (LocalModels.shiftMatrix Q (-s) e) (A.B.placeImage ℓ S) := by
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
    hL.hDetUnit q u' u _ n (mul_eq_one_comm.1 hu) hn, ArithmeticModel2.localHeight, frobenius_lift_map_standard_shift,
    Closed2.heightAt_map_invertible hr (A.B.pure2 q _).1 n.pt.2, ← ArithmeticModel2.localHeight,
        hL.hDetUnit q w w' S n hw hn]

omit [Fintype ι] in
theorem intMatrixCast_smul_one [DecidableEq ι] (c : ℤ) :
    intMatrixCast (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.CoordPolynomial) • (1 : Matrix ι ι A.CoordPolynomial) := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_map_of_mul_eq_smul_one {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.CoordPolynomial}
    {r : Matrix (Fin e) (Fin (e + 1)) A.CoordPolynomial} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.CoordPolynomial) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (toFieldMatrix l)).map (toFieldMatrix r) = S := by
  have hu : IsUnit ((((Q : A.CoordPolynomial) ^ e : A.CoordPolynomial) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [SubmoduleModel.Sub.map_map2, ← univariateOver_mul, hr, univariateOver_smul_one, SubmoduleModel.Sub.map_smul_of_isUnit hu,
      SubmoduleModel.Sub.map_one2]

theorem inf_endo_ker_eq_bot_of_injective {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.CoordPolynomial}
    {r : Matrix (Fin e) (Fin (e + 1)) A.CoordPolynomial}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.CoordPolynomial) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (toFieldMatrix l) ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.CoordPolynomial) ^ e : A.CoordPolynomial) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.comap_comap2, ← univariateOver_mul, hr, univariateOver_smul_one,
    SubmoduleModel.Sub.comap_smul_of_isUnit hu, SubmoduleModel.Sub.comap_one, inf_bot_eq, SubmoduleModel.Sub.map_bot2]

theorem shift_inverse_defect_eq_val_mul_dim (hM : EvalShiftChangeOfBasis) {s : A.CoordPolynomial} {Q : ℕ} (hQ : 0 < Q)
    (hc : IsCoprime s (Q : A.CoordPolynomial)) {e : ℕ}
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
    show ((Q : A.CoordPolynomial) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.CoordPolynomial) by
      push_cast; rfl, ← intMatrixCast_smul_one, A.B.op_intMatrix,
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
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.CoordPolynomial) ^ (e - 1 - a)) : logHouse x ≤
        ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have hQLower : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ hQLower) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.CoordPolynomial) ^ (e - 1 - a) : A.CoordPolynomial) : A.F) =
          ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤
            (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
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
  have hQLower : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hQLower)
  obtain ⟨-, K⟩ := hSubspace.2 r (S.map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e))) _ (primesUpTo2 Q)
    (SubmoduleModel.Generated.map _ hS) hc0 fun k i => logHouse_monomial_le2 A hQ hs (hRSpec k i)
  have hsum : ∑ ℓ ∈ primesUpTo2 Q, Real.log ℓ *
      (A.B.opDefect ℓ r (S.map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e)))).toReal =
          e * Real.log Q * FiniteRankModel.size2 S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.opDefect ℓ r (S.map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * FiniteRankModel.size2 S := fun ℓ => by
      rw [shift_inverse_defect_eq_val_mul_dim A ℓ hM hQ hc hr, ENNReal.toReal_ofReal
          (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, sum_log_mul_valuation_pow hQ]
  rw [inf_endo_ker_eq_bot_of_injective A hQ hr, map_map_of_mul_eq_smul_one A hQ hr,
      (ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms.deg_bot_top_zero A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold degreeWithLocalHeight degreeMapError
  rw [local_height_map_coprime_shift A hM hSubspace.1 hn hc]
  have hlg := dim_le_card_index A S
  rw [Fintype.card_fin] at hlg
  have hDimNonneg := FiniteRankModel.dim_nonneg S
  have hσ : 0 ≤ degreeErrorConstant2 A.F := by unfold degreeErrorConstant2; positivity
  have hlog := Real.log_nonneg hQLower
  have hmid : FiniteRankModel.size2 S * Real.log Q ≤ e * Real.log Q * FiniteRankModel.size2 S - FiniteRankModel.size2 S *
      (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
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

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

private theorem const_unit_matrix_mul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem const_unit_matrix_mul_const {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ :
        Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem evalRow_eq_sum {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    LocalModels.evalRow (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • LocalModels.coord2 R e i := by
  ext x c
  simp [LocalModels.evalRow, LocalModels.coord2, Matrix.sum_apply, Fin.val_inj]

private theorem sigmaTensor_map_coord_le {K : Type} [Field K] {M : FiniteRankModel.{0} K} {e : ℕ}
    (V : Fin e → M.Sub Unit) (i : Fin e) :
    (LocalModels.productSub V).map (LocalModels.coord2 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (LocalModels.mem_sigmaTensor_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [arithmeticAction_apply, LocalModels.coord2, Fin.val_inj]

variable (A : LocalExpansionData) (ℓ : Nat.Primes)

private theorem op_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoordPolynomial)
    {S S' : (A.bracket2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem op_frobeniusLift_le {ι : Type} [Fintype ι] (t : Matrix Unit ι A.CoordPolynomial) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.placeImage ℓ S) ≤ (A.bracket2 ℓ).T.o := by
  refine (A.B.op_sub ℓ t S).trans ?_
  rw [← (A.bracket2 ℓ).lift_top2, ← A.B.embeddingEq]
  exact (A.B.placeImage ℓ).mono le_top

private theorem map_scalar_le (c : A.CoordPolynomial) (V : A.M.Sub Unit) :
    V.map (toFieldMatrix (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : act2 A.M.W (toFieldMatrix (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [arithmeticAction_apply]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem scalar_op_frobenius_lift_le (c : A.CoordPolynomial) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.placeImage ℓ V) ≤ A.B.placeImage ℓ V :=
  (A.B.op_sub ℓ _ _).trans ((A.B.placeImage ℓ).mono (map_scalar_le A _ _))

private theorem nat_scalar_op_eq_of_not_dvd {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.CoordPolynomial)) (A.B.placeImage ℓ V) = A.B.placeImage ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.CoordPolynomial)) =
      intMatrixCast A.CoordPolynomial ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.of_apply]
    push_cast
    rfl
  have hValZero : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.op_intMatrix, A.B.shiftOverlap ℓ _ (A.B.pure2 ℓ V).1.1 _ hm0, hValZero, Nat.cast_zero,
    Closed2.shift_zero (A.B.pure2 ℓ V).1.1]

private theorem scalar_op_eq_of_unit_multiple (c d : A.CoordPolynomial) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m)
    (h : (m : A.CoordPolynomial) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.placeImage ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.placeImage ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.placeImage ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.CoordPolynomial)) (A.B.placeImage ℓ V)) := by
            rw [nat_scalar_op_eq_of_not_dvd A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.CoordPolynomial))
        (A.B.placeImage ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.placeImage ℓ V) := by
      rw [← const_unit_matrix_mul_const, mul_comm, h]

theorem eval_lift_le_weighted_sup : EvalLiftLeWeightedSup := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.CoordPolynomial := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with hDataZ
  set g : Matrix (Fin 2) (Fin 2) A.CoordPolynomial := !![1, (N v : A.CoordPolynomial); 0, 1] with hg
  set coeffRow : Fin e → Matrix Unit (Fin e) A.CoordPolynomial := fun i => LocalModels.coord2 A.CoordPolynomial e i * LocalModels.symPowMatrix g e with hCf
  have hG : C.E.product_le_sections e ≤ (LocalModels.productSub fun j : Fin e => Z j).map
      (LocalModels.symPowMatrix (intMatrixCast A.F (ClassWordReduction.branchSpace (N v))) e) := by
    have h0 : C.E.product_le_sections e ≤ (LocalModels.productSub fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map
        (LocalModels.symPowMatrix (C.E.g v) e) :=
      iInf_le (fun w => (LocalModels.productSub fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map
          (LocalModels.symPowMatrix (C.E.g w) e)) v
    rwa [C.E.cast v, C.mappedLift v, C.component2 v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (coeffRow i) (A.B.placeImage ℓ (C.E.product_le_sections e)) ≤ A.B.placeImage ℓ (Z i) := by
    intro i
    refine (A.B.op_sub ℓ _ _).trans ((A.B.placeImage ℓ).mono ((SubmoduleModel.Sub.map_mono2 _ hG).trans ?_))
    have hgn : intMatrixCast A.F (ClassWordReduction.branchSpace (N v)) * g.map (algebraMap A.CoordPolynomial A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, intMatrixCast, ClassWordReduction.branchSpace, Matrix.mul_apply,
          Fin.sum_univ_two]
    have hc : (LocalModels.coord2 A.CoordPolynomial e i).map (algebraMap A.CoordPolynomial A.F) = LocalModels.coord2 A.F e i := by
      ext x c
      simp [LocalModels.coord2, apply_ite (algebraMap A.CoordPolynomial A.F)]
    have ht : toFieldMatrix (coeffRow i) * LocalModels.symPowMatrix (intMatrixCast A.F (ClassWordReduction.branchSpace (N v))) e =
        LocalModels.coord2 A.F e i := by
      rw [toFieldMatrix, Matrix.map_mul, hc, LocalModels.map_symPowMatrix, Matrix.mul_assoc, ← LocalModels.symPowMatrix_mul, hgn,
          LocalModels.symPowMatrix_one,
        Matrix.mul_one]
    rw [SubmoduleModel.Sub.map_map2, ht]
    exact sigmaTensor_map_coord_le _ i
  have hExpand : LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.CoordPolynomial) ^ (e - 1 - i)) * coeffRow i := by
    have h1 : LocalModels.symPowMatrix !![1, -(N v : A.CoordPolynomial); 0, 1] e * LocalModels.symPowMatrix g e = 1 := by
      rw [← LocalModels.symPowMatrix_mul]
      have : g * !![1, -(N v : A.CoordPolynomial); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, LocalModels.symPowMatrix_one]
    calc LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e
        = LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e * LocalModels.symPowMatrix !![1, -(N v : A.CoordPolynomial); 0, 1] e * LocalModels.symPowMatrix g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = LocalModels.evalRow (u, (Q : A.CoordPolynomial)) e * LocalModels.symPowMatrix g e := by
          rw [LocalModels.evalRow_mul_symPowMatrix]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [evalRow_eq_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, const_unit_matrix_mul]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have hExpFactor : ∀ i : ℕ, ((m ^ i : ℕ) : A.CoordPolynomial) * (u ^ i * (Q : A.CoordPolynomial) ^ (e - 1 - i)) =
      a ^ i * (b ^ i * (Q : A.CoordPolynomial) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [hExpand]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.placeImage ℓ (C.E.product_le_sections e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.CoordPolynomial))
        (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (op_mono A ℓ _ (op_frobeniusLift_le A ℓ _ _))
  rw [A.B.op_mul]
  refine (op_mono A ℓ _ (coef i)).trans ?_
  rw [scalar_op_eq_of_unit_multiple A ℓ _ _ (hm' i) (hExpFactor i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [const_unit_matrix_mul_const, A.B.op_mul]
    refine le_sup_of_le_left ((op_mono A ℓ _ (scalar_op_frobenius_lift_le A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j)
        (A.B.placeImage ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.CoordPolynomial) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, const_unit_matrix_mul_const, A.B.op_mul]
    exact le_sup_of_le_right (op_mono A ℓ _ (op_frobeniusLift_le A ℓ _ _))

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
