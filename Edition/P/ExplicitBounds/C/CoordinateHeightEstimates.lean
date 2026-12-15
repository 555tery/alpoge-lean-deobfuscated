/- Reading edition
Combines logarithmic height estimates for powers of q, floor logarithms, remainders and
quotients to bound every rational coordinate of the lowered solution by its target
exponent times the scaled height parameter.
-/

import P.ExplicitBounds.L.LoweredSystemConstruction

noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory MvPolynomial

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith

private lemma fourK_pos (hk : 1 ≤ k) : (0 : ℝ) < fourK k := by
  unfold fourK; exact_mod_cast (show 0 < 4 * k by omega)

private lemma scaleFactor_pos2 (hk : 1 ≤ k) : (0 : ℝ) < scaleFactor2 n k := by
  unfold scaleFactor2; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos (by omega) 2)

private lemma log_q_bounds {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (hIndexJ : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (hQLe13 : (q : ℝ) ≤ 2 * (fourK k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ slackEpsilon k * J ∧ Q' * Real.log q ≤ J ∧
      (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  set m : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with hm
  have hJ' : m ^ 2 ≤ J := by push_cast at hIndexJ; linarith
  have hOneLeK6 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeKPowEight : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hOneLeK6
  have hKPowSixLeEight : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hOneLeK6 (by norm_num)
  have hKSqLePowEight : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hOneLeK6 (by norm_num)
  have hQPrimeNonneg : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hScaledQPrimeLeM : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by nlinarith
  have hQPrimeMulKSqLeM : (Q' : ℝ) * k ^ 2 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left hKSqLePowEight hQPrimeNonneg]
  have hm1 : 1 ≤ m := by nlinarith
  have hMLeJ : m ≤ J := by nlinarith
  have hS : m ≤ √J := Real.le_sqrt_of_sq_le hJ'
  have hSqrtJMulSelf : √J * √J = J := Real.mul_self_sqrt (by linarith)
  have hScaleEqFourK : (fourK k : ℝ) = 4 * k := by unfold fourK; push_cast; ring
  have hScaleMulJPos : 0 < (fourK k : ℝ) * J := mul_pos (fourK_pos hk) (by linarith)
  have hW : (fourK k : ℝ) * J ≤ J * J := by
    rw [hScaleEqFourK]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have hPos23 : (0 : ℝ) < q := by positivity
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * (2 * Real.log J) := by
    calc Real.log q ≤ Real.log (2 * ((fourK k : ℝ) * J) ^ 10) := Real.log_le_log hPos23 hQLe13
      _ = Real.log 2 + 10 * Real.log ((fourK k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hScaleMulJPos.ne'), Real.log_pow]; push_cast; ring
      _ ≤ Real.log 2 + 10 * Real.log (J * J) := by gcongr
      _ = Real.log 2 + 10 * (2 * Real.log J) := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 := log_le_two_sqrt (x := J) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * √J := by nlinarith [Real.sqrt_nonneg J]
  have hLogLe19 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ √J * (41 * √J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * J := by linear_combination 41 * hSqrtJMulSelf
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 * Real.log q ≤ m * Real.log q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL.le
    rw [slackEpsilon, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le]

private lemma denomExponent_bounds {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hIndexJ : 0 ≤ J)
    (hr : (0 : ℝ) < scaleFactor2 n k) :
    J / scaleFactor2 n k ≤ denomExponent n k q J * Real.log q ∧
      (denomExponent n k q J : ℝ) * Real.log q ≤ J / scaleFactor2 n k + Real.log q := by
  have h0 : 0 ≤ J / ((scaleFactor2 n k : ℝ) * Real.log q) := by positivity
  have he : J / ((scaleFactor2 n k : ℝ) * Real.log q) * Real.log q = J / scaleFactor2 n k := by
    field_simp
  unfold denomExponent
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  · calc _ ≤ (J / ((scaleFactor2 n k : ℝ) * Real.log q) + 1) * Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h0).le hL.le
      _ = J / scaleFactor2 n k + Real.log q := by rw [add_mul, he, one_mul]

private lemma abs_le_exp_logHeight (x : ℤ) : |(x : ℝ)| ≤ Real.exp (ArithmeticCore.integerLogHeight x) := by
  rw [ArithmeticCore.integerLogHeight, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _

private lemma logHeight_of_pos {U : ℤ} (h : 0 < U) : ArithmeticCore.integerLogHeight U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [ArithmeticCore.integerLogHeight, abs_of_pos (by linarith), max_eq_right h1]

private lemma mul_log_le_logHeight {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ ArithmeticCore.integerLogHeight U := by
  rw [ArithmeticCore.integerLogHeight, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    (le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _)))

private lemma logHeight_le_mul_log {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    ArithmeticCore.integerLogHeight y ≤ i * Real.log q := by
  rw [ArithmeticCore.integerLogHeight, ← Real.log_pow]
  exact Real.log_le_log (one_pos.trans_le (le_max_left _ _))
    (max_le (one_le_pow₀ (by exact_mod_cast hq)) (by exact_mod_cast h))

private lemma pow_log_bracket {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q (show U.toNat ≠ 0 by omega))
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

private lemma support_card_le_of_total_degree_le (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := fun a ha i =>
    (Finsupp.le_degree i a).trans ((MvPolynomial.le_totalDegree ha).trans h)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro a ha b hb hab
    ext i
    have h2 := congrArg Fin.val (congrFun hab i)
    have := key a ha i
    have := key b hb i
    simp only at h2
    omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

omit [Fintype ι] in
private lemma abs_eval_le (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {degreeBound7 : ℕ} {J : ℝ} (hPos24 : 0 < degreeBound7)
    (hc : ∀ a, (degreeBound7 : ℝ) * ArithmeticCore.integerLogHeight (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / degreeBound7) * B ^ weightedDegree w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (nsmul_eq_mul _ _).le)
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  have hcd : ArithmeticCore.integerLogHeight (U.coeff d) ≤ J / degreeBound7 := by
    rw [le_div_iff₀ (by exact_mod_cast hPos24)]; linarith [hc d]
  refine mul_le_mul ((abs_le_exp_logHeight _).trans (Real.exp_le_exp.2 hcd)) ?_
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ weightedDegree w U := pow_le_pow_right₀ hB (Finset.le_sup (f := Finsupp.weight w) hd)

private lemma logHeight_le_rounded {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hIndexJ : 0 ≤ J)
    (hr : (0 : ℝ) < scaleFactor2 n k) {x : ℤ} {t : ℝ} (h : ArithmeticCore.integerLogHeight x ≤ t * J) :
    ArithmeticCore.integerLogHeight x ≤ ((denomExponent n k q J * ⌈(scaleFactor2 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h2 := (denomExponent_bounds (n := n) (k := k) (q := q) hL hIndexJ hr).1
  calc ArithmeticCore.integerLogHeight x ≤ t * J := h
    _ = ((scaleFactor2 n k : ℝ) * t) * (J / scaleFactor2 n k) := by field_simp
    _ ≤ (⌈(scaleFactor2 n k : ℝ) * t⌉₊ : ℝ) * (denomExponent n k q J * Real.log q) := by
        gcongr
        · exact Nat.le_ceil _
    _ = _ := by push_cast; ring

private lemma fourK_cancel (hk : 1 ≤ k) (x J : ℝ) :
    x / fourK k * (fourK k * J) = x * J ∧
      1 / (4 * (fourK k : ℝ)) * (fourK k * J) = J / 4 := by
  have := fourK_pos hk
  constructor <;> field_simp

private lemma le_fourK_mul (hk : 1 ≤ k) {J : ℝ} (hIndexJ : 0 ≤ J) : J ≤ fourK k * J :=
  le_mul_of_one_le_left hIndexJ (by unfold fourK; exact_mod_cast (show 1 ≤ 4 * k by omega))

private lemma mul_sub_le_of_le {Q' : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (hIndexJ : 0 ≤ J)
    (h : a ≤ b) : (Q' : ℝ) * (a - b) ≤ fourK k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
    (hIndexJ.trans (le_fourK_mul hk hIndexJ))

private lemma nat_mul_cast_bound {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

private lemma denomExponent_log_le {q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q)
    (hIndexJ : 0 ≤ J) (hr : (0 : ℝ) < scaleFactor2 n k) (hη : Real.log q ≤ slackEpsilon k * J) :
    (denomExponent n k q J : ℝ) * Real.log q ≤ baseExponent n k * (fourK k * J) := by
  have h := (denomExponent_bounds (n := n) (k := k) (q := q) hL hIndexJ hr).2
  rw [baseExponent, (fourK_cancel hk _ _).1]
  linarith [show (1 / (scaleFactor2 n k : ℝ) + slackEpsilon k) * J =
    J / scaleFactor2 n k + slackEpsilon k * J by ring]

private lemma floorLog_estimates {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (hLogHeight3 : ArithmeticCore.integerLogHeight U ≤ J / 4) (hQLog : Q' * Real.log q ≤ J) (hIndexJ : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤
        1 / (4 * (fourK k : ℝ)) * (fourK k * J) ∧
      (Q' : ℝ) * (ArithmeticCore.integerLogHeight U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ fourK k * J := by
  obtain ⟨h1, h2⟩ := pow_log_bracket hq hU
  have a1 := mul_log_le_logHeight (by omega) h1
  have a2 := logHeight_le_mul_log (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [(fourK_cancel hk 0 J).2]; linarith, ?_⟩
  calc (Q' : ℝ) * (ArithmeticCore.integerLogHeight U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := hQLog
    _ ≤ fourK k * J := le_fourK_mul hk hIndexJ

private lemma remainder_estimates {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (hLogHeight3 : ArithmeticCore.integerLogHeight U ≤ J / 4) (hη : Real.log q ≤ slackEpsilon k * J) (hIndexJ : 0 ≤ J)
    (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / 4 + slackEpsilon k) / fourK k * (fourK k * J) ∧
      (Q' : ℝ) * (ArithmeticCore.integerLogHeight (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ fourK k * J := by
  obtain ⟨h1, h2⟩ := pow_log_bracket hq hU
  have a1 := mul_log_le_logHeight (by omega) h1
  have h3 := Int.emod_nonneg ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, mul_sub_le_of_le hk hIndexJ
    (logHeight_le_mul_log (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [(fourK_cancel hk _ _).1]
  push_cast
  linarith [show (1 / 4 + slackEpsilon k) * J = J / 4 + slackEpsilon k * J by ring]

private lemma quotient_abs_le {q : ℕ} {U : ℤ} (hU : 0 < U) (a i : ℕ)
    (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤
      (q : ℤ) ^ (a + 1) := by
  set N := (q : ℤ) ^ a * (q : ℤ) ^ (i + 1)
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hU.ne',
    abs_of_nonneg (Int.ediv_nonneg (by positivity) hU.le)]
  have h5 : N ≤ (q : ℤ) ^ (a + 1) * U := by
    calc N = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right ((Int.ediv_mul_le N hU.ne').trans h5) hU

private lemma quotient_estimates {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (hIndexJ : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < scaleFactor2 n k)
    (hη : Real.log q ≤ slackEpsilon k * J) :
    ((denomExponent n k q J + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / (scaleFactor2 n k : ℝ) + 2 * slackEpsilon k) / fourK k * (fourK k * J) ∧
      (Q' : ℝ) * (ArithmeticCore.integerLogHeight (((q : ℤ) ^ denomExponent n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ denomExponent n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((denomExponent n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ fourK k * J := by
  obtain ⟨h1, -⟩ := pow_log_bracket hq hU
  have h2 := (denomExponent_bounds (n := n) (k := k) (q := q) hL hIndexJ hr).2
  refine ⟨?_, mul_sub_le_of_le hk hIndexJ
    (logHeight_le_mul_log (by omega) (quotient_abs_le hU _ _ h1))⟩
  rw [(fourK_cancel hk _ _).1]
  push_cast
  linarith [show (1 / (scaleFactor2 n k : ℝ) + 2 * slackEpsilon k) * J =
    J / scaleFactor2 n k + 2 * (slackEpsilon k * J) by ring]

private lemma power_value_estimates {Q' degreeBound7 q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (hIndexJ : 0 ≤ J)
    (hr : (0 : ℝ) < scaleFactor2 n k)
    (hI : (denomExponent n k q J : ℝ) * Real.log q ≤ baseExponent n k * (fourK k * J))
    (hQK : (Q' : ℝ) * k ^ 2 ≤ J) (hQLe3 : Q' + 1 ≤ degreeBound7) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, ArithmeticCore.integerLogHeight (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (hBound18 :
        ArithmeticCore.PolynomialBound k degreeBound7 J U)
    (hU : 0 < eval z U) :
    ((denomExponent n k q J * weightedDegree (scaledWeight n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (weightedDegree (scaledWeight n k τ) U : ℝ) * baseExponent n k * (fourK k * J) ∧
      (Q' : ℝ) * (ArithmeticCore.integerLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((denomExponent n k q J * weightedDegree (scaledWeight n k τ) U : ℕ) : ℝ) * Real.log q) ≤
        fourK k * J := by
  refine ⟨nat_mul_cast_bound hI, ?_⟩
  set I := denomExponent n k q J
  set E := weightedDegree (scaledWeight n k τ) U
  have hPos23 : 0 < q := by omega
  have hQPos : (0 : ℝ) < q := by exact_mod_cast hPos23
  have hPos24 : 0 < degreeBound7 := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ I := one_le_pow₀ (by exact_mod_cast hq.le)
  have hAbsZBound : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ I) ^ scaledWeight n k τ l := by
    intro l
    rw [← pow_mul, ← Real.exp_log (pow_pos hQPos _), Real.log_pow]
    exact (abs_le_exp_logHeight _).trans (Real.exp_le_exp.2 (logHeight_le_rounded hL hIndexJ hr (hz l)))
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    exact_mod_cast (support_card_le_of_total_degree_le U hBound18.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
  have hEvalUPos : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / degreeBound7) * ((q : ℝ) ^ I) ^ E := by positivity
  have h2 : ((eval z U : ℤ) : ℝ) ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / degreeBound7) * ((q : ℝ) ^ I) ^ E) :=
    (le_abs_self _).trans ((abs_eval_le U z _ hB hAbsZBound hPos24 hBound18.2).trans
      (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤
      k * Real.log ((k : ℝ) + 1) + (J / degreeBound7 + ((I * E : ℕ) : ℝ) * Real.log q) := by
    calc _ ≤ Real.log (((k : ℝ) + 1) ^ k * (Real.exp (J / degreeBound7) * ((q : ℝ) ^ I) ^ E)) :=
          Real.log_le_log hEvalUPos h2
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (by positivity), Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  have h5 := mul_log_le_logHeight hPos23 (pow_log_bracket hq hU).1
  rw [logHeight_of_pos hU] at h5
  have hLogLe19 : ArithmeticCore.integerLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤
      (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    logHeight_le_mul_log hPos23 (abs_of_nonneg (by positivity)).le
  have h7 : k * Real.log ((k : ℝ) + 1) ≤ k * k := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  have hQPrimeMulDivLeJ : (Q' : ℝ) * (J / degreeBound7) ≤ J := by
    have hDenomPos : (0 : ℝ) < degreeBound7 := by exact_mod_cast hPos24
    calc (Q' : ℝ) * (J / degreeBound7) ≤ degreeBound7 * (J / degreeBound7) := by gcongr; exact_mod_cast (by omega : Q' ≤ degreeBound7)
      _ = J := by field_simp
  have hHeightSubLogBound : ArithmeticCore.integerLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) - ((I * E : ℕ) : ℝ) * Real.log q ≤
      k ^ 2 + J / degreeBound7 := by
    rw [sq]; linarith
  have hOneLeK6 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ (Q' : ℝ) * (k ^ 2 + J / degreeBound7) := mul_le_mul_of_nonneg_left hHeightSubLogBound (Nat.cast_nonneg _)
    _ ≤ J + J := by rw [mul_add]; exact add_le_add hQK hQPrimeMulDivLeJ
    _ ≤ fourK k * J := by unfold fourK; push_cast; nlinarith

theorem coordinate_height_estimates (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {degreeBound7 Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (hIndexJ : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ degreeBound7) (hC : ArithmeticCore.ConstantTuple2.arithmeticHypotheses s k degreeBound7 J z ρ u g τ γ) (hq : q.Prime)
    (hQLe13 : (q : ℝ) ≤ 2 * (fourK k * J) ^ 10) (l : LiftedVar ι φ s) :
    exponentValue n k q J τ z u l * Real.log q ≤ targetExponent n k τ u l * (fourK k * J) ∧
      Q' * (ArithmeticCore.integerLogHeight (numeratorValue n k q J z u l) - exponentValue n k q J τ z u l * Real.log q) ≤
        fourK k * J := by
  have hk : 1 ≤ k := by omega
  have hOneLtQ := hq.one_lt
  obtain ⟨hL, hη, hQLog, hQK, hQAuxBound⟩ := log_q_bounds hk hIndexJ hOneLtQ hQLe13
  have hr : (0 : ℝ) < scaleFactor2 n k := scaleFactor_pos2 hk
  have hI := denomExponent_log_le (n := n) hk hL hQAuxBound.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨nat_mul_cast_bound hI,
      mul_sub_le_of_le hk hQAuxBound.le (logHeight_le_rounded hL hQAuxBound.le hr (hz l).1)⟩
  · refine ⟨hI, mul_sub_le_of_le hk hQAuxBound.le ?_⟩
    simp only [numeratorValue, ArithmeticCore.integerLogHeight, Int.cast_one, abs_one, max_self, Real.log_one]
    positivity
  · obtain ⟨hBound18, -, hpos, hLogHeight3⟩ := (hu j j.2).1 f
    fin_cases a
    · exact floorLog_estimates hk hOneLtQ hpos hLogHeight3 hQLog hQAuxBound.le
    · exact power_value_estimates hk hOneLtQ hι hL hQAuxBound.le hr hI hQK hQ (fun l => (hz l).1) hBound18 hpos
    · exact remainder_estimates hk hOneLtQ hpos hLogHeight3 hη hQAuxBound.le _
    · exact quotient_estimates hk hOneLtQ hpos hQAuxBound.le hL hr hη

end ArithBounds.WeightedHomogenization
