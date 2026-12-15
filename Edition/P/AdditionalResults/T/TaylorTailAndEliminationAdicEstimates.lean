/- Reading edition
Expands the Taylor remainder and scaled tail, then combines their identity with
nonarchimedean estimates to bound the tail discrepancy and evaluated elimination
polynomial.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.KernelTestConstruction

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E

noncomputable section

variable {F : Type*} [Field F]

theorem aeval_first_block_variable (y q : Fin 5 → F) (i : Fin 5) : aeval (jInvariantFromQR y q) (firstBlockVariable i) = y i := by
  simp [firstBlockVariable, jInvariantFromQR]

theorem aeval_second_block_variable (y q : Fin 5 → F) (i : Fin 5) : aeval (jInvariantFromQR y q) (secondBlockVariable i) = q i := by
  simp only [secondBlockVariable, jInvariantFromQR, aeval_X]
  exact Fin.append_right y q i

theorem aeval_bind_first_coordinates (y q : Fin 5 → F) (b : Y) : aeval (jInvariantFromQR y q) (bind₁ firstBlockVariable b) = aeval y b := by
  simp only [aeval_bind₁, aeval_first_block_variable]

theorem aeval_lift_first_coordinates (y q : Fin 5 → F) (b : Y) : aeval (jInvariantFromQR y q) (liftFirstCoordinates b) = aeval y b :=
  aeval_bind_first_coordinates y q b

theorem aeval_first_coordinate_difference (y q : Fin 5 → F) : aeval (jInvariantFromQR y q) firstCoordinateDifference = q 0 - y 0 := by
  simp [firstCoordinateDifference, aeval_first_block_variable, aeval_second_block_variable]

theorem factorial_cast_ne_zero (F : Type*) [Field F] [CharZero F] (j : ℕ) : (j.factorial : F) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)

theorem aeval_coordinate_taylor_remainder [CharZero F] (y q : Fin 5 → F) (μ : ℕ) (i : Fin 5) :
    aeval (jInvariantFromQR y q) (taylorRemainderPoly μ i) = (μ.factorial : F) * q i -
      ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) *
        aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j := by
  simp only [taylorRemainderPoly, map_sub, map_mul, map_natCast, map_sum, map_pow, aeval_second_block_variable, aeval_first_block_variable, aeval_bind_first_coordinates]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ μ := by simpa [Nat.lt_succ_iff] using hj
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (factorial_cast_ne_zero F j)]

theorem aeval_combined_taylor_remainder (y q : Fin 5 → F) (μ c : ℕ) :
    aeval (jInvariantFromQR y q) (combinedTaylorRemainder μ c) = (μ.factorial : F) * (q 0 - y 0) ^ (μ + 1) +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (jInvariantFromQR y q) (taylorRemainderPoly μ (CyclicIsogenyBounds.M.parameterIndex3 i)) := by
  simp [combinedTaylorRemainder, aeval_first_coordinate_difference]

theorem eval_scaled_taylor_tail [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (t : F) :
    (scaledTaylorTail μ T c).eval₂ (ev (jInvariantFromQR y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T, (c : F) ^ (i.val + 1) * μ.factorial *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (CyclicIsogenyBounds.M.parameterIndex3 i))) * t ^ (j - μ - 1) := by
  simp only [scaledTaylorTail, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  congr 1
  · simp [ev]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ T := (Finset.mem_Ioo.1 hj).2.le
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, aeval_lift_first_coordinates, eq_intCast,
    Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (factorial_cast_ne_zero F j)]
  simp

theorem sum_range_split2 (μ T : ℕ) (h : μ < T) (f : ℕ → F) :
    ∑ j ∈ Finset.range T, f j = ∑ j ∈ Finset.range (μ + 1), f j + ∑ j ∈ Finset.Ioo μ T, f j := by
  rw [← Finset.sum_range_add_sum_Ico f (show μ + 1 ≤ T by omega)]
  congr 1

theorem scaled_taylor_remainder_split [CharZero F] (μ T : ℕ) (h : μ < T) (t target5 : F) (a : ℕ → F) :
    (T.factorial : F) * ((μ.factorial : F) * target5 - ∑ j ∈ Finset.range (μ + 1),
        ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j) -
      t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
    (μ.factorial : F) * ((T.factorial : F) * (target5 - ∑ j ∈ Finset.range T, a j * t ^ j / (j.factorial : F))) := by
  have e1 : (T.factorial : F) * ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j =
      ∑ j ∈ Finset.range (μ + 1), (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
      ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : μ + 1 ≤ j := (Finset.mem_Ioo.1 hj).1
    have : t ^ j = t ^ (μ + 1) * t ^ (j - μ - 1) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [sum_range_split2 μ T h, mul_sub, e1, e2, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem combined_remainder_sub_tail_eq [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (h : μ < T) (ht : q 0 - y 0 ≠ 0) :
    (T.factorial : F) * aeval (jInvariantFromQR y q) (combinedTaylorRemainder μ c) / (q 0 - y 0) ^ μ -
        (q 0 - y 0) * (scaledTaylorTail μ T c).eval₂ (ev (jInvariantFromQR y q)) (q 0 - y 0) =
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * (μ.factorial : F) *
        ((T.factorial : F) * (q (CyclicIsogenyBounds.M.parameterIndex3 i) - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X (CyclicIsogenyBounds.M.parameterIndex3 i))) * (q 0 - y 0) ^ j / (j.factorial : F))) / (q 0 - y 0) ^ μ := by
  have htm : (q 0 - y 0) ^ μ ≠ 0 := pow_ne_zero _ ht
  set t := q 0 - y 0 with htDef
  have hB : (scaledTaylorTail μ T c).eval₂ (ev (jInvariantFromQR y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (CyclicIsogenyBounds.M.parameterIndex3 i))) * t ^ (j - μ - 1) := by
    rw [eval_scaled_taylor_tail]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [← Finset.sum_div, eq_div_iff htm]
  calc _ = (T.factorial : F) * aeval (jInvariantFromQR y q) (combinedTaylorRemainder μ c) - t ^ (μ + 1) *
        (scaledTaylorTail μ T c).eval₂ (ev (jInvariantFromQR y q)) t := by rw [sub_mul, div_mul_cancel₀ _ htm]; ring
    _ = (T.factorial : F) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (jInvariantFromQR y q) (taylorRemainderPoly μ (CyclicIsogenyBounds.M.parameterIndex3 i)) -
        t ^ (μ + 1) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (CyclicIsogenyBounds.M.parameterIndex3 i))) * t ^ (j - μ - 1) := by
      rw [aeval_combined_taylor_remainder, hB]; ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aeval_coordinate_taylor_remainder]
      linear_combination (c : F) ^ (i.val + 1) *
        scaled_taylor_remainder_split μ T h t (q (CyclicIsogenyBounds.M.parameterIndex3 i)) (fun j => aeval y ((D ℤ)^[j] (X (CyclicIsogenyBounds.M.parameterIndex3 i))))

section Abs
variable {F : Type*} [Field F] [NumberField F]

theorem adic_abs_sum_le (w : HeightOneSpectrum (𝓞 F)) {ι : Type*} (s : Finset ι) (f : ι → F) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, Core.adicAbs2 w (f i) ≤ b) : Core.adicAbs2 w (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem adic_abs_nat_cast_le_one (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Core.adicAbs2 w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n

theorem adic_abs_int_cast_le_one (w : HeightOneSpectrum (𝓞 F)) (n : ℤ) : Core.adicAbs2 w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w n

theorem adicAbs_mul (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.adicAbs2 w (a * b) = Core.adicAbs2 w a * Core.adicAbs2 w b := AbsoluteValue.map_mul _ a b

theorem adic_abs_div (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.adicAbs2 w (a / b) = Core.adicAbs2 w a / Core.adicAbs2 w b := map_div₀ (NumberField.HeightOneSpectrum.adicAbv F w) a b

theorem adic_abs_pow (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.adicAbs2 w (a ^ n) = Core.adicAbs2 w a ^ n := AbsoluteValue.map_pow _ a n

theorem adic_abs_sub_comm (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.adicAbs2 w (a - b) = Core.adicAbs2 w (b - a) := AbsoluteValue.map_sub _ a b

end Abs

theorem witt_hensel_taylor_tail_bound : WittHenselTaylorTailBound := by
  intro F _ _ w y q μ T' c hT' ht hShift
  rw [combined_remainder_sub_tail_eq y q μ (T' + μ) c (by omega) ht]
  refine adic_abs_sum_le w _ _ _ (by positivity) fun i _ => ?_
  obtain ⟨-, -, -, hE⟩ := hShift
  have hECoord := hE (CyclicIsogenyBounds.M.parameterIndex3 i) (by fin_cases i <;> simp [CyclicIsogenyBounds.M.parameterIndex3])
  have hAbsPos3 : 0 < Core.adicAbs2 w (q 0 - y 0) := AbsoluteValue.pos _ ht
  rw [adic_abs_div, adicAbs_mul, adic_abs_pow, div_le_iff₀ (pow_pos hAbsPos3 _), ← pow_add]
  have hc : Core.adicAbs2 w ((c : F) ^ (i.val + 1) * (μ.factorial : F)) ≤ 1 := by
    have : (c : F) ^ (i.val + 1) * (μ.factorial : F) = ((c ^ (i.val + 1) * μ.factorial : ℕ) : F) := by
      push_cast; ring
    rw [this]; exact adic_abs_nat_cast_le_one w _
  calc _ ≤ 1 * Core.adicAbs2 w (q 0 - y 0) ^ (T' + μ) :=
        mul_le_mul hc hECoord (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

section Charts2
variable {F : Type*} [Field F] [NumberField F]

theorem adic_abs_le_one_of_valuation_le_one (w : HeightOneSpectrum (𝓞 F)) (x : F) (h : w.valuation F x ≤ 1) :
    Core.adicAbs2 w x ≤ 1 := by
  have h1 := (WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).2 h
  show (NumberField.HeightOneSpectrum.adicAbv F w) x ≤ 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem adic_abs_aeval_le_one (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.adicAbs2 w (z i) ≤ 1)
    (P : TenVarPoly) : Core.adicAbs2 w (aeval z P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using adic_abs_int_cast_le_one w a
  | add p r hp hr =>
    rw [map_add]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, adicAbs_mul]
    exact mul_le_one₀ hp (AbsoluteValue.nonneg _ _) (hz i)

theorem adic_abs_eval2_le_one (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.adicAbs2 w (z i) ≤ 1)
    (p : Polynomial TenVarPoly) (t : F) (ht : Core.adicAbs2 w t ≤ 1) : Core.adicAbs2 w (p.eval₂ (ev z) t) ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine adic_abs_sum_le w _ _ _ zero_le_one fun n _ => ?_
  rw [adicAbs_mul, adic_abs_pow]
  exact mul_le_one₀ (adic_abs_aeval_le_one w z hz _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) (pow_le_one₀ (AbsoluteValue.nonneg _ _) ht)

theorem adic_abs_pow_sub_pow_le (w : HeightOneSpectrum (𝓞 F)) (a b : F) (ha : Core.adicAbs2 w a ≤ 1)
    (hb : Core.adicAbs2 w b ≤ 1) (i : ℕ) : Core.adicAbs2 w (a ^ i - b ^ i) ≤ Core.adicAbs2 w (a - b) := by
  rw [← geom_sum₂_mul, adicAbs_mul]
  have : Core.adicAbs2 w (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) ≤ 1 := by
    refine adic_abs_sum_le w _ _ _ zero_le_one fun j _ => ?_
    rw [adicAbs_mul, adic_abs_pow, adic_abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (AbsoluteValue.nonneg _ _) ha) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) hb)
  calc _ ≤ 1 * Core.adicAbs2 w (a - b) := mul_le_mul_of_nonneg_right this (AbsoluteValue.nonneg _ _)
    _ = _ := one_mul _

end Charts2

section HasBoundedAnnihilatingPolynomial
variable {F : Type*} [Field F]

theorem reversed_scaled_sum_eq_zero (k : ℕ) (b : ℕ → F) (IsCompatibleTransition2 V s : F) (hs : s ≠ 0)
    (h : ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) = 0) :
    ∑ i ∈ Finset.range (k + 1), b (k - i) * IsCompatibleTransition2 ^ (k - i) * (IsCompatibleTransition2 * V / s) ^ i = 0 := by
  have hsk : s ^ k ≠ 0 := pow_ne_zero _ hs
  have key : s ^ k * ∑ i ∈ Finset.range (k + 1), b (k - i) * IsCompatibleTransition2 ^ (k - i) * (IsCompatibleTransition2 * V / s) ^ i =
      IsCompatibleTransition2 ^ k * ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect (fun n => IsCompatibleTransition2 ^ k * (b n * s ^ n * V ^ (k - n)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have e1 : k + 1 - 1 - i = k - i := by omega
    have e2 : k - (k - i) = i := by omega
    have hSPowSplit : s ^ k = s ^ (k - i) * s ^ i := by rw [← pow_add]; congr 1; omega
    have hThetaPowSplit : IsCompatibleTransition2 ^ k = IsCompatibleTransition2 ^ (k - i) * IsCompatibleTransition2 ^ i := by rw [← pow_add]; congr 1; omega
    simp only [e1, e2]
    rw [hSPowSplit, hThetaPowSplit, div_pow, mul_pow]
    field_simp
  rw [h, mul_zero] at key
  exact (mul_eq_zero.1 key).resolve_left hsk

theorem ev_comp_bind_eq_ev (ξ x : Fin 10 → F) (lam : Fin 10 → TenVarPoly) (hx : ∀ i, aeval ξ (lam i) = x i) :
    (ev ξ).comp (bind₁ lam : TenVarPoly →ₐ[ℤ] TenVarPoly).toRingHom = ev x := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [ev]
  · intro i; simp [ev, hx]

theorem eval_combined_elimination_polynomial (ξ x : Fin 10 → F) (lam : Fin 10 → TenVarPoly) (hx : ∀ i, aeval ξ (lam i) = x i)
    (μ T' c : ℕ) (N weightAt : Polynomial TenVarPoly) (α β' : TenVarPoly) (t : F) :
    ((combinedEliminationPolynomial lam μ T' c N weightAt α β').map (ev ξ)).eval t =
      (((T' + μ).factorial : F) ^ weightAt.natDegree) * aeval ξ α * (N.map (ev ξ)).eval t +
        aeval ξ β' * ∑ i ∈ Finset.range (weightAt.natDegree + 1), aeval ξ (weightAt.coeff (weightAt.natDegree - i)) *
          ((T' + μ).factorial : F) ^ (weightAt.natDegree - i) *
          (t * (scaledTaylorTail μ (T' + μ) c).eval₂ (ev x) t) ^ i := by
  have hb : ((scaledTaylorTail μ (T' + μ) c).map (bind₁ lam)).map (ev ξ) = (scaledTaylorTail μ (T' + μ) c).map (ev x) := by
    rw [Polynomial.map_map]
    congr 1
    exact ev_comp_bind_eq_ev ξ x lam hx
  simp only [combinedEliminationPolynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_pow, Polynomial.map_X, hb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map]
  simp [ev]

end HasBoundedAnnihilatingPolynomial

theorem elimination_polynomial_adic_bound : EliminationPolynomialAdicBound := by
  intro F _ _ w y q ξ lam hx hξ μ T' c N weightAt α β' ht hN hP hcong
  have hXiLeOne : ∀ i, Core.adicAbs2 w (ξ i) ≤ 1 := fun i => adic_abs_le_one_of_valuation_le_one w _ (hξ i)
  have hxa : ∀ i, Core.adicAbs2 w (jInvariantFromQR y q i) ≤ 1 := fun i => by rw [← hx i]; exact adic_abs_aeval_le_one w ξ hXiLeOne _
  have hAbsPos3 : Core.adicAbs2 w (q 0 - y 0) ≤ 1 := by rw [← aeval_first_coordinate_difference y q]; exact adic_abs_aeval_le_one w _ hxa _
  set t := q 0 - y 0 with htDef
  set B := (scaledTaylorTail μ (T' + μ) c).eval₂ (ev (jInvariantFromQR y q)) t with hBDef4
  set V := aeval (jInvariantFromQR y q) (combinedTaylorRemainder μ c) with hVDef2
  set k := weightAt.natDegree with hk
  set IsCompatibleTransition2 : F := ((T' + μ).factorial : F) with hAuxEstimate5
  have hMulBLeOne : Core.adicAbs2 w (t * B) ≤ 1 := by
    rw [adicAbs_mul]
    exact mul_le_one₀ hAbsPos3 (AbsoluteValue.nonneg _ _) (adic_abs_eval2_le_one w _ hxa _ t hAbsPos3)
  have htT : Core.adicAbs2 w t ^ T' ≤ 1 := pow_le_one₀ (AbsoluteValue.nonneg _ _) hAbsPos3
  have hua : Core.adicAbs2 w (IsCompatibleTransition2 * V / t ^ μ) ≤ 1 := by
    have : IsCompatibleTransition2 * V / t ^ μ = (IsCompatibleTransition2 * V / t ^ μ - t * B) + t * B := by ring
    rw [this]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hcong.trans htT) hMulBLeOne)
  have hS0 := reversed_scaled_sum_eq_zero k (fun n => aeval ξ (weightAt.coeff n)) IsCompatibleTransition2 V (t ^ μ) (pow_ne_zero _ ht) hP
  rw [eval_combined_elimination_polynomial ξ (jInvariantFromQR y q) lam hx, hN, mul_zero, zero_add, adicAbs_mul]
  refine (mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) (adic_abs_aeval_le_one w ξ hXiLeOne β')).trans ?_
  rw [← sub_zero (∑ i ∈ Finset.range (k + 1), _), ← hS0, ← Finset.sum_sub_distrib]
  refine adic_abs_sum_le w _ _ _ (pow_nonneg (AbsoluteValue.nonneg _ _) _) fun i _ => ?_
  rw [← mul_sub, adicAbs_mul]
  have h1 : Core.adicAbs2 w (aeval ξ (weightAt.coeff (k - i)) * IsCompatibleTransition2 ^ (k - i)) ≤ 1 := by
    rw [adicAbs_mul, adic_abs_pow]
    exact mul_le_one₀ (adic_abs_aeval_le_one w ξ hXiLeOne _) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) (adic_abs_nat_cast_le_one w _))
  have h2 : Core.adicAbs2 w ((t * B) ^ i - (IsCompatibleTransition2 * V / t ^ μ) ^ i) ≤ Core.adicAbs2 w t ^ T' := by
    refine (adic_abs_pow_sub_pow_le w _ _ hMulBLeOne hua i).trans ?_
    rw [adic_abs_sub_comm]
    exact hcong
  calc _ ≤ 1 * Core.adicAbs2 w t ^ T' := mul_le_mul h1 h2 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

end
end CyclicIsogenyBounds.X.KernelTestConstruction

namespace CyclicIsogenyBounds.X

theorem witt_hensel_taylor_tail_bound2 : CyclicIsogenyBounds.X.WittHenselTaylorTailBound := CyclicIsogenyBounds.X.KernelTestConstruction.witt_hensel_taylor_tail_bound

theorem elimination_polynomial_adic_bound2 : CyclicIsogenyBounds.X.EliminationPolynomialAdicBound := CyclicIsogenyBounds.X.KernelTestConstruction.elimination_polynomial_adic_bound

end CyclicIsogenyBounds.X
