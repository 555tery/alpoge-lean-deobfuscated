/- Reading edition
Combines power-bound logarithm estimates and difference-quotient valuation inequalities to
bound the finite-place logarithmic supremum of pluriform coefficients using a standard
certificate, its log-Jacobian, non-unit indicators, and exceptional-place penalties.
-/

import P.Arithmetic.H.HeightBoundReductionChain
import P.Arithmetic.C.CertificateTestsAndFrameIntegrality

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound

private theorem log_iSup_le_of_pow_le {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ImportedModel k K} (Δ : WeightedEquationSystem Y) (P : StatementData.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

private theorem place_pow_le_of_difference_quotient {F : Type} [Field F] [NumberField F] (z : RationalPoint2 K F) (w : FinitePlace F)
    (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : differenceQuotient Δ P ι m f u y i ∈ z.A) (hQuotLe2 : w (z.val (differenceQuotient Δ P ι m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (hIndexJ : ι (P.logJacobian2 u) ∈ z.A) (hJacNeZero3 : ι (P.logJacobian2 u) ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (ι (P.logJacobian2 u))) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = differenceQuotient Δ P ι m f u y i * y ^ m * ι (P.logJacobian2 u) ^ (m * Δ.level) := by
    simp only [differenceQuotient, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← val_pow_of_mem4 z hfi, key, mem_and_val_mul z (mul_mem hq (pow_mem hy m)) (pow_mem hIndexJ _),
    mem_and_val_mul z hq (pow_mem hy m), val_pow_of_mem4 z hy, val_pow_of_mem4 z hIndexJ, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (ι (P.logJacobian2 u))) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (differenceQuotient Δ P ι m f u y i)) *
        (w (z.val y) ^ m * w (z.val (ι (P.logJacobian2 u))) ^ (m * Δ.level)) := by ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (ι (P.logJacobian2 u))) ^ (m * Δ.level)) :=
        mul_le_mul_of_nonneg_right hQuotLe2 h0
    _ = _ := by ring

open Classical in
theorem finite_place_log_bound_of_standard {F : Type} [Field F] [NumberField F] [Algebra k F] (z : RationalPoint2 K F) (w : FinitePlace F)
    (c : LocalCondition Δ P) (u : Fin P.n → P.K) (hc : IsStandard Δ P c) (hu : eventual_base_mem Δ P c = some u)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (hA : ∀ a ∈ standardIntegralElements Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ standardSmallElements Δ P c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (hPowLe67 : z.val (f 0) ≠ 0)
    (hIndexJ : ι (P.logJacobian2 u) ∈ z.A) (hJ' : (ι (P.logJacobian2 u))⁻¹ ∈ z.A)
    (hx : ∀ i, Y.x i ∈ z.A) (hx' : ∀ i, (Y.x i)⁻¹ ∈ z.A) (hE : ∀ j l, evalEquation Δ j l ∈ z.A) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.logJacobian2 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.IsExceptionalPlace (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := one_lt_abs_norm_maximal_ideal3 w
  have hLogNormBound : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have hNPos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have hJacNeZero3 : ι (P.logJacobian2 u) ≠ 0 := (map_ne_zero ι).2 (log_jacobian_ne_zero_of_standard Δ P hc hu)
  have hValPos : 0 < w (z.val (ι (P.logJacobian2 u))) := FinitePlace.pos_iff.2 (val_ne_zero_of_inv_mem z hIndexJ hJ' hJacNeZero3)
  have hL : Δ.level ≠ 0 := Δ.levelPos.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hLeOfPowNorm : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (ι (P.logJacobian2 u))) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.logJacobian2 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.IsExceptionalPlace (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := log_iSup_le_of_pow_le w (fun i => z.val (f i)) hL hPowLe67 (mul_pos (pow_pos hValPos m) (pow_pos hNPos m)).le h
    rw [Real.log_mul (pow_pos hValPos m).ne' (pow_pos hNPos m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have hLeOfPow : (∀ i, w (z.val (f i)) ^ Δ.level ≤ (w (z.val (ι (P.logJacobian2 u))) ^ m) ^ Δ.level) →
      ((if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        if Δ.IsExceptionalPlace (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.logJacobian2 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.IsExceptionalPlace (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h hle
    have hS := log_iSup_le_of_pow_le w (fun i => z.val (f i)) hL hPowLe67 (pow_pos hValPos m).le h
    rw [Real.log_pow] at hS
    nlinarith [mul_le_mul_of_nonneg_left hle hm]
  have hA' : ∀ a ∈ integralElements Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [standardIntegralElements, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ smallElements Δ P c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [standardSmallElements, hc, ↓reduceIte] using hb)
  cases c with
  | integer n => simp [eventual_base_mem] at hu
  | unit u' =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply (show P.logJacobian2 u' ≠ 0 from hc)
      rw [StatementData.Pair.logJacobian2]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hw1 : ∀ i, w (z.val (ι (u' i))) = 1 := by
      intro i
      obtain ⟨ha, hb2⟩ := hA' (ι (u' i)) (by simp [integralElements])
      obtain ⟨hb, hb1⟩ := hA' (ι (u' i))⁻¹ (by simp [integralElements])
      have hValUNeZero : z.val (ι (u' i)) ≠ 0 := val_ne_zero_of_inv_mem z ha hb ((map_ne_zero ι).2 (hu0 i))
      rw [val_inv_of_mem z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 hValUNeZero)] at hb1
      exact le_antisymm hb2 hb1
    refine hLeOfPow (fun i => ?_) ?_
    · have hq := hA' (differenceQuotient Δ P ι m f u' 1 i) (by simp [integralElements])
      refine (place_pow_le_of_difference_quotient Δ P ι m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) hIndexJ hJacNeZero3).trans ?_
      rw [val_one2, map_one, one_pow, mul_one, pow_mul]
    · have hno : ¬ ∃ i, w (z.val (ι (u' i))) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
      simp only [hno, ↓reduceIte]
      split_ifs <;> linarith
  | small u' x =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [smallElements])
    have hxLe := place_le_inv_norm_of_lt_one w hx1
    refine hLeOfPowNorm fun i => ?_
    have hq := hA' (differenceQuotient Δ P ι m f u' (x ^ Δ.level) i) (by simp [integralElements])
    refine (place_pow_le_of_difference_quotient Δ P ι m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2) hq.1 hq.2 (hf i)
      hIndexJ hJacNeZero3).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) hxLe _
    rw [val_pow_of_mem4 z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg hValPos.le _) _)
  | eqn u' x j b l =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, hx0, hcSpec⟩ := hc
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [smallElements])
    have hxbNeZero : Y.x b ≠ 0 := Y.x_ne b
    have hyb : z.val (Y.x b) ≠ 0 := val_ne_zero_of_inv_mem z (hx b) (hx' b) hxbNeZero
    have hBaseValPos : 0 < w (z.val (Y.x b)) := FinitePlace.pos_iff.2 hyb
    have hValEqn : ∀ l', z.val (evalEquation Δ j l') = aeval (fun i => z.val (Y.x i)) (Δ.eqn j l') := fun l' =>
      (aeval_mem_and_val_eq6 z hk Y.x hx (Δ.eqn j l')).2
    have hBaseValMax : ∀ i, w (z.val (Y.x i)) ≤ w (z.val (Y.x b)) := by
      intro i
      have h := (hA' (Y.x i / Y.x b) (by simp [integralElements])).2
      rwa [val_div_of_mem z (hx i) (hx b) (hx' b), map_div₀, div_le_one hBaseValPos] at h
    have hEquationValBound : ∀ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l')) ≤
        w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l)) := by
      intro l'
      rw [← hValEqn, ← hValEqn]
      have hq := hA' (evalEquation Δ j l' / evalEquation Δ j l) (by simp [integralElements])
      have e : evalEquation Δ j l' = evalEquation Δ j l' / evalEquation Δ j l * evalEquation Δ j l := (div_mul_cancel₀ _ hcSpec).symm
      calc w (z.val (evalEquation Δ j l')) = w (z.val (evalEquation Δ j l' / evalEquation Δ j l * evalEquation Δ j l)) := by rw [← e]
        _ = w (z.val (evalEquation Δ j l' / evalEquation Δ j l)) * w (z.val (evalEquation Δ j l)) := by
          rw [mem_and_val_mul z hq.1 (hE j l), map_mul]
        _ ≤ w (z.val (evalEquation Δ j l)) := mul_le_of_le_one_left (apply_nonneg w _) hq.2
    have hX : w (z.val x) * w (z.val (Y.x b)) ^ Δ.deg j = w (z.val (evalEquation Δ j l)) := by
      have ha := hA' (x * Y.x b ^ Δ.deg j / evalEquation Δ j l) (by simp [integralElements])
      have ha' := hA' (evalEquation Δ j l / (x * Y.x b ^ Δ.deg j)) (by simp [integralElements])
      have hMulInvEqOne : x * Y.x b ^ Δ.deg j / evalEquation Δ j l * (evalEquation Δ j l / (x * Y.x b ^ Δ.deg j)) = 1 := by
        rw [div_mul_div_comm, mul_comm (x * Y.x b ^ Δ.deg j) (evalEquation Δ j l)]
        exact div_self (mul_ne_zero hcSpec (mul_ne_zero hx0 (pow_ne_zero _ hxbNeZero)))
      have hw := congrArg w (congrArg z.val hMulInvEqOne)
      rw [mem_and_val_mul z ha.1 ha'.1, map_mul, val_one2, map_one] at hw
      have h0 := apply_nonneg w (z.val (x * Y.x b ^ Δ.deg j / evalEquation Δ j l))
      have h1 : w (z.val (x * Y.x b ^ Δ.deg j / evalEquation Δ j l)) = 1 := le_antisymm ha.2 (by nlinarith [ha'.2])
      have e : x * Y.x b ^ Δ.deg j = x * Y.x b ^ Δ.deg j / evalEquation Δ j l * evalEquation Δ j l :=
        (div_mul_cancel₀ _ hcSpec).symm
      have he := congrArg w (congrArg z.val e)
      rw [mem_and_val_mul z hxA (pow_mem (hx b) _), val_pow_of_mem4 z (hx b), mem_and_val_mul z ha.1 (hE j l), map_mul, map_mul,
        map_pow, h1, one_mul] at he
      exact he
    have hSupRatio : (⨆ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l'))) /
        (⨆ i, w (z.val (Y.x i))) ^ Δ.deg j = w (z.val x) := by
      rw [sup_ratio_eq_of_maximal_indices Δ (fun i => z.val (Y.x i)) w j b l hBaseValMax hEquationValBound, ← hValEqn, ← hX,
        mul_div_assoc, div_self (pow_pos hBaseValPos _).ne', mul_one]
    have hbound : ∀ i, w (z.val (f i)) ^ Δ.level ≤
        (w (z.val (ι (P.logJacobian2 u'))) ^ m) ^ Δ.level * (w (z.val x) ^ Δ.weight j) ^ m := by
      intro i
      have hq := hA' (differenceQuotient Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [integralElements])
      have h := place_pow_le_of_difference_quotient Δ P ι m f z w u' (x ^ Δ.weight j) i (pow_mem hxA _) (pow_ne_zero _ hx0) hq.1 hq.2
        (hf i) hIndexJ hJacNeZero3
      rwa [val_pow_of_mem4 z hxA, map_pow, pow_mul] at h
    by_cases hCase13 : Δ.IsExceptionalPlace (fun i => z.val (Y.x i)) w
    · refine hLeOfPow (fun i => (hbound i).trans ?_) ?_
      · exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hValPos.le _) _)
          (pow_le_one₀ (pow_nonneg (apply_nonneg w _) _) (pow_le_one₀ (apply_nonneg w _) hx1.le))
      · simp only [hCase13, ↓reduceIte]
        split_ifs <;> linarith
    · have hAux := ratio_pow_le_inv_norm_of_not_exceptional Δ (fun i => z.val (Y.x i)) w j hCase13 (hSupRatio ▸ hx1)
      rw [hSupRatio] at hAux
      refine hLeOfPowNorm fun i => (hbound i).trans ?_
      calc _ ≤ (w (z.val (ι (P.logJacobian2 u'))) ^ m) ^ Δ.level *
            ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) hAux m)
            (pow_nonneg (pow_nonneg hValPos.le _) _)
        _ = _ := by ring

end ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound
