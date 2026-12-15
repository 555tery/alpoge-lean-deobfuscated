/- Reading edition
Combines logarithmic estimates, polynomial evaluation bounds, and quotient and remainder
inequalities to control exponents and excess logarithmic heights of every extended
coordinate.
-/

import P.Arithmetic.E.ExtendedSetupSpecifications

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial

theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Real.log_sqrt hx
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h)
    linarith

theorem log_and_scaled_parameter_bounds {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (hIndexJ : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (hqLe8 : (q : ℝ) ≤ 2 * (weightDenominator k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ smallSlack k * J ∧ Q' * Real.log q ≤ J ∧ (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) := ⟨_, rfl⟩
  have hJ' : m ^ 2 ≤ J := by rw [hm]; push_cast at hIndexJ; norm_num at hIndexJ ⊢; linarith
  have hOneLeK18 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeKPowEight : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hOneLeK18
  have hKPowSixLeEight : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hOneLeK18 (by norm_num)
  have hKSqLePowEight : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hOneLeK18 (by norm_num)
  have hKLePowEight : (k : ℝ) ≤ (k : ℝ) ^ 8 := by simpa using pow_le_pow_right₀ hOneLeK18 (show 1 ≤ 8 by norm_num)
  have hQNonneg : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hm1 : 10 ^ 4 * (k : ℝ) ^ 8 ≤ m := by rw [hm]; nlinarith
  have hMLower : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by rw [hm]; nlinarith
  have hQkLeM : (Q' : ℝ) * k ^ 2 ≤ m := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left hKSqLePowEight hQNonneg]
  have hm0 : 1 ≤ m := by linarith
  have hMLeJ : m ≤ J := by nlinarith
  have hS : m ≤ Real.sqrt J := by
    have h := Real.sqrt_le_sqrt hJ'
    rwa [Real.sqrt_sq (by linarith)] at h
  have hSqrtMulSqrt : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt J := by linarith
  have hWeightDenEq : (weightDenominator k : ℝ) = 4 * k := by unfold weightDenominator; push_cast; ring
  have hDenMulPos : 0 < (weightDenominator k : ℝ) * J := by rw [hWeightDenEq]; exact mul_pos (by linarith) (by linarith)
  have hW : (weightDenominator k : ℝ) * J ≤ J * J := by
    rw [hWeightDenEq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * Real.log ((weightDenominator k : ℝ) * J) := by
    calc Real.log q ≤ Real.log (2 * ((weightDenominator k : ℝ) * J) ^ 10) := Real.log_le_log hQNonneg2 hqLe8
      _ = Real.log 2 + 10 * Real.log ((weightDenominator k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hDenMulPos.ne'), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((weightDenominator k : ℝ) * J) ≤ 2 * Real.log J := by
    calc Real.log ((weightDenominator k : ℝ) * J) ≤ Real.log (J * J) := Real.log_le_log hDenMulPos hW
      _ = 2 * Real.log J := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h3 : Real.log J ≤ 2 * Real.sqrt J := log_le_two_mul_sqrt (by linarith)
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * Real.sqrt J := by linarith
  have h6 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ Real.sqrt J * (41 * Real.sqrt J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * (Real.sqrt J * Real.sqrt J) := by ring
      _ = 41 * J := by rw [hSqrtMulSqrt]
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 ≤ m := by nlinarith
    have hMulLe33 := mul_le_mul_of_nonneg_right h7 hL.le
    unfold smallSlack
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · have hMulLe33 := mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le
    nlinarith

theorem ceil_exponent_log_bounds {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hIndexJ : 0 ≤ J)
    (hr : (0 : ℝ) < stageCount n k) :
    J / stageCount n k ≤ hQIndep n k q J * Real.log q ∧ (hQIndep n k q J : ℝ) * Real.log q ≤ J / stageCount n k + Real.log q := by
  have h0 : 0 ≤ J / ((stageCount n k : ℝ) * Real.log q) := div_nonneg hIndexJ (mul_pos hr hL).le
  have h1 := Nat.le_ceil (J / ((stageCount n k : ℝ) * Real.log q))
  have h2 := Nat.ceil_lt_add_one h0
  have he : J / ((stageCount n k : ℝ) * Real.log q) * Real.log q = J / stageCount n k := by
    field_simp
  unfold hQIndep
  constructor
  · calc J / stageCount n k = J / ((stageCount n k : ℝ) * Real.log q) * Real.log q := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hL.le
  · calc (⌈J / ((stageCount n k : ℝ) * Real.log q)⌉₊ : ℝ) * Real.log q
        ≤ (J / ((stageCount n k : ℝ) * Real.log q) + 1) * Real.log q := mul_le_mul_of_nonneg_right h2.le hL.le
      _ = J / stageCount n k + Real.log q := by rw [add_mul, he, one_mul]

theorem div_scale_mul_scaled_height {k : ℕ} (hk : 1 ≤ k) (x J : ℝ) : x / weightDenominator k * (weightDenominator k * J) = x * J := by
  have : (0 : ℝ) < weightDenominator k := by unfold weightDenominator; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem quarter_weight_mul_scaled_height {k : ℕ} (hk : 1 ≤ k) (J : ℝ) : 1 / (4 * (weightDenominator k : ℝ)) * (weightDenominator k * J) = J / 4 := by
  have : (0 : ℝ) < weightDenominator k := by unfold weightDenominator; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem height_le_scaled_height {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (hIndexJ : 0 ≤ J) : J ≤ weightDenominator k * J :=
  le_mul_of_one_le_left hIndexJ (by unfold weightDenominator; exact_mod_cast (show 1 ≤ 4 * k by omega))

theorem integer_log_height_eq_log_of_pos {U : ℤ} (h : 0 < U) : integerLogHeight U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [integerLogHeight, abs_of_pos (by linarith), max_eq_right h1]

theorem mul_log_le_integer_log_height_of_pow_le {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ integerLogHeight U := by
  have h1 : ((q : ℝ) ^ i) ≤ max 1 |(U : ℝ)| :=
    le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _))
  rw [integerLogHeight, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hq) _) h1

theorem integer_log_height_le_of_abs_le_pow {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    integerLogHeight y ≤ i * Real.log q := by
  have hOneLePow19 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  have h1 : max 1 |(y : ℝ)| ≤ (q : ℝ) ^ i :=
    max_le hOneLePow19 (by exact_mod_cast h)
  rw [integerLogHeight, ← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1

theorem abs_le_pow_of_log_height_le {q m : ℕ} (hq : 0 < q) {x : ℤ} (h : integerLogHeight x ≤ m * Real.log q) :
    |(x : ℝ)| ≤ (q : ℝ) ^ m := by
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : max 1 |(x : ℝ)| = Real.exp (integerLogHeight x) := by
    rw [integerLogHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have h2 : Real.exp ((m : ℝ) * Real.log q) = (q : ℝ) ^ m := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hQNonneg2 _)]
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (integerLogHeight x) := h1
    _ ≤ Real.exp ((m : ℝ) * Real.log q) := Real.exp_le_exp.2 h
    _ = (q : ℝ) ^ m := h2

theorem abs_le_exp_div_of_mul_log_height_le {c : ℤ} {count6 : ℕ} {J : ℝ} (hSegPos : 0 < count6) (h : (count6 : ℝ) * integerLogHeight c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / count6) := by
  have h1 : integerLogHeight c ≤ J / count6 := by
    rw [le_div_iff₀ (by exact_mod_cast hSegPos)]; linarith
  have h2 : max 1 |(c : ℝ)| = Real.exp (integerLogHeight c) := by
    rw [integerLogHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (integerLogHeight c) := h2
    _ ≤ Real.exp (J / count6) := Real.exp_le_exp.2 h1

theorem support_card_le_degree_succ_pow2 {ι : Type} [Fintype ι] (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := by
    intro a ha i
    refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans h)
    by_cases hi : a i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun j => a j) (fun j _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩) ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a ha b hb hab
      ext i
      have h2 := congrArg Fin.val (congrFun hab i)
      have h3 := key a ha i
      have h4 := key b hb i
      simp only at h2
      omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

theorem abs_eval_le_weighted_degree_bound {ι : Type} (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ}
    (hB : 1 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {count6 : ℕ} {J : ℝ} (hSegPos : 0 < count6)
    (hc : ∀ a, (count6 : ℝ) * integerLogHeight (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / count6) * B ^ weightedDegree2 w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (abs_le_exp_div_of_mul_log_height_le hSegPos (hc d)) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ weightedDegree2 w U := pow_le_pow_right₀ hB (Finset.le_sup (f := fun a => Finsupp.weight w a) hd)

theorem pow_nat_log_le_and_lt_pow_succ {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h0 : U.toNat ≠ 0 := by omega
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q h0)
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

theorem scaled_sub_le_of_le {Q' k : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (hIndexJ : 0 ≤ J) (h : a ≤ b) :
    (Q' : ℝ) * (a - b) ≤ weightDenominator k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans (hIndexJ.trans (height_le_scaled_height hk hIndexJ))

theorem cast_mul_mul_le_of_mul_le {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

theorem ceil_exp_log_le_scaled_weight {n k q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (hIndexJ : 0 ≤ J)
    (hr : (0 : ℝ) < stageCount n k) (hη : Real.log q ≤ smallSlack k * J) :
    (hQIndep n k q J : ℝ) * Real.log q ≤ baseWeight3 n k * (weightDenominator k * J) := by
  have h := (ceil_exponent_log_bounds (n := n) (k := k) (q := q) hL hIndexJ hr).2
  rw [baseWeight3, div_scale_mul_scaled_height hk]
  have : (1 / (stageCount n k : ℝ) + smallSlack k) * J = J / stageCount n k + smallSlack k * J := by ring
  linarith

theorem log_height_le_rounded_exp_mul_log {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hIndexJ : 0 ≤ J)
    (hr : (0 : ℝ) < stageCount n k) {x : ℤ} {t : ℝ} (h : integerLogHeight x ≤ t * J) :
    integerLogHeight x ≤ ((hQIndep n k q J * ⌈(stageCount n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h1 : (stageCount n k : ℝ) * t ≤ ⌈(stageCount n k : ℝ) * t⌉₊ := Nat.le_ceil _
  have h2 := (ceil_exponent_log_bounds (n := n) (k := k) (q := q) hL hIndexJ hr).1
  have h3 : t * J = ((stageCount n k : ℝ) * t) * (J / stageCount n k) := by field_simp
  calc integerLogHeight x ≤ t * J := h
    _ = ((stageCount n k : ℝ) * t) * (J / stageCount n k) := h3
    _ ≤ (⌈(stageCount n k : ℝ) * t⌉₊ : ℝ) * (J / stageCount n k) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg hIndexJ hr.le)
    _ ≤ (⌈(stageCount n k : ℝ) * t⌉₊ : ℝ) * (hQIndep n k q J * Real.log q) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((hQIndep n k q J * ⌈(stageCount n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by push_cast; ring

theorem eval_coordinate_height_bounds {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hHeightLe38 : integerLogHeight U ≤ J / 4) (hQLogLe : Q' * Real.log q ≤ J) (hIndexJ : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤ 1 / (4 * (weightDenominator k : ℝ)) * (weightDenominator k * J) ∧
    (Q' : ℝ) * (integerLogHeight U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ weightDenominator k * J := by
  obtain ⟨h1, h2⟩ := pow_nat_log_le_and_lt_pow_succ hq hU
  have a1 := mul_log_le_integer_log_height_of_pow_le (by omega) h1
  have a2 := integer_log_height_le_of_abs_le_pow (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [quarter_weight_mul_scaled_height hk]; linarith, ?_⟩
  calc (Q' : ℝ) * (integerLogHeight U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := hQLogLe
    _ ≤ weightDenominator k * J := height_le_scaled_height hk hIndexJ

theorem remainder_coordinate_height_bounds {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hHeightLe38 : integerLogHeight U ≤ J / 4) (hη : Real.log q ≤ smallSlack k * J) (hIndexJ : 0 ≤ J) (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / 4 + smallSlack k) / weightDenominator k * (weightDenominator k * J) ∧
    (Q' : ℝ) * (integerLogHeight (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ weightDenominator k * J := by
  obtain ⟨h1, h2⟩ := pow_nat_log_le_and_lt_pow_succ hq hU
  have a1 := mul_log_le_integer_log_height_of_pow_le (by omega) h1
  have h3 : 0 ≤ ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U := Int.emod_nonneg _ hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, scaled_sub_le_of_le hk hIndexJ
    (integer_log_height_le_of_abs_le_pow (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [div_scale_mul_scaled_height hk]
  push_cast
  have : (1 / 4 + smallSlack k) * J = J / 4 + smallSlack k * J := by ring
  linarith

theorem abs_power_quotient_le_pow {q : ℕ} (hq : 0 < q) {U : ℤ} (hU : 0 < U) (a i : ℕ) (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤ (q : ℤ) ^ (a + 1) := by
  have hPowNonneg : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) := by positivity
  have h1 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U =
      U * ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U) := by rw [Int.emod_def]; ring
  rw [h1, Int.mul_ediv_cancel_left _ hU.ne']
  have h2 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U := Int.ediv_nonneg hPowNonneg hU.le
  have h3 := Int.ediv_mul_le ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) hU.ne'
  have h4 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
  have h5 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) ≤ (q : ℤ) ^ (a + 1) * U := by
    rw [h4]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_of_nonneg h2]
  exact le_of_mul_le_mul_right (h3.trans h5) hU

theorem quotient_coordinate_height_bounds {n k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hIndexJ : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < stageCount n k) (hη : Real.log q ≤ smallSlack k * J) :
    ((hQIndep n k q J + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / (stageCount n k : ℝ) + 2 * smallSlack k) / weightDenominator k * (weightDenominator k * J) ∧
    (Q' : ℝ) * (integerLogHeight (((q : ℤ) ^ hQIndep n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ hQIndep n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((hQIndep n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ weightDenominator k * J := by
  obtain ⟨h1, -⟩ := pow_nat_log_le_and_lt_pow_succ hq hU
  have h2 := (ceil_exponent_log_bounds (n := n) (k := k) (q := q) hL hIndexJ hr).2
  refine ⟨?_, scaled_sub_le_of_le hk hIndexJ
    (integer_log_height_le_of_abs_le_pow (by omega) (abs_power_quotient_le_pow (by omega) hU _ _ h1))⟩
  rw [div_scale_mul_scaled_height hk]
  push_cast
  have : (1 / (stageCount n k : ℝ) + 2 * smallSlack k) * J = J / stageCount n k + 2 * (smallSlack k * J) := by ring
  linarith

theorem power_coordinate_height_bounds {ι : Type} [Fintype ι] {n k Q' count6 q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (hIndexJ : 0 ≤ J) (hr : (0 : ℝ) < stageCount n k)
    (hIQ : (hQIndep n k q J : ℝ) * Real.log q ≤ baseWeight3 n k * (weightDenominator k * J))
    (hQkLe : (Q' : ℝ) * k ^ 2 ≤ J) (hScaledQLe : Q' + 1 ≤ count6) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, integerLogHeight (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (hUBound17 : SmallHeight k count6 J U) (hU : 0 < eval z U) :
    ((hQIndep n k q J * weightedDegree2 (ackermannBound2 n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (weightedDegree2 (ackermannBound2 n k τ) U : ℝ) * baseWeight3 n k * (weightDenominator k * J) ∧
    (Q' : ℝ) * (integerLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((hQIndep n k q J * weightedDegree2 (ackermannBound2 n k τ) U : ℕ) : ℝ) * Real.log q) ≤ weightDenominator k * J := by
  refine ⟨cast_mul_mul_le_of_mul_le hIQ, ?_⟩
  have hQNonneg2 : 0 < q := by omega
  have hQPos : (0 : ℝ) < q := by exact_mod_cast hQNonneg2
  have hOneLeK18 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hSegPos : 0 < count6 := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ hQIndep n k q J := one_le_pow₀ (by exact_mod_cast hQNonneg2)
  have hZBound : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ hQIndep n k q J) ^ ackermannBound2 n k τ l := by
    intro l
    rw [← pow_mul]
    exact abs_le_pow_of_log_height_le hQNonneg2 (log_height_le_rounded_exp_mul_log hL hIndexJ hr (hz l))
  have h1 := abs_eval_le_weighted_degree_bound U z (ackermannBound2 n k τ) hB hZBound hSegPos hUBound17.2
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    have := (support_card_le_degree_succ_pow2 U hUBound17.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
    exact_mod_cast this
  have hEvalUPos : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / count6) * ((q : ℝ) ^ hQIndep n k q J) ^ weightedDegree2 (ackermannBound2 n k τ) U :=
    mul_pos (Real.exp_pos _) (pow_pos (pow_pos hQPos _) _)
  have h2 : ((eval z U : ℤ) : ℝ) ≤
      ((k : ℝ) + 1) ^ k * (Real.exp (J / count6) * ((q : ℝ) ^ hQIndep n k q J) ^ weightedDegree2 (ackermannBound2 n k τ) U) :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤ k * Real.log ((k : ℝ) + 1) +
      (J / count6 + ((hQIndep n k q J * weightedDegree2 (ackermannBound2 n k τ) U : ℕ) : ℝ) * Real.log q) := by
    calc Real.log ((eval z U : ℤ) : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ k *
          (Real.exp (J / count6) * ((q : ℝ) ^ hQIndep n k q J) ^ weightedDegree2 (ackermannBound2 n k τ) U)) := Real.log_le_log hEvalUPos h2
      _ = k * Real.log ((k : ℝ) + 1) +
          (J / count6 + ((hQIndep n k q J * weightedDegree2 (ackermannBound2 n k τ) U : ℕ) : ℝ) * Real.log q) := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (pow_pos (pow_pos hQPos _) _).ne', Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  obtain ⟨h4, -⟩ := pow_nat_log_le_and_lt_pow_succ hq hU
  have h5 := mul_log_le_integer_log_height_of_pow_le hQNonneg2 h4
  rw [integer_log_height_eq_log_of_pos hU] at h5
  have h6 : integerLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤ (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    integer_log_height_le_of_abs_le_pow hQNonneg2 (abs_of_nonneg (by positivity)).le
  have h7 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  have hMulLe := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hMulLe33 : (Q' : ℝ) * (J / count6) ≤ J := by
    have hDenomPos : (0 : ℝ) < count6 := by exact_mod_cast hSegPos
    have : (Q' : ℝ) ≤ count6 := by exact_mod_cast (show Q' ≤ count6 by omega)
    calc (Q' : ℝ) * (J / count6) ≤ count6 * (J / count6) := mul_le_mul_of_nonneg_right this (div_nonneg hIndexJ hDenomPos.le)
      _ = J := by field_simp
  have hLogDiff : integerLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
      ((hQIndep n k q J * weightedDegree2 (ackermannBound2 n k τ) U : ℕ) : ℝ) * Real.log q ≤ k ^ 2 + J / count6 := by
    rw [sq]; linarith
  calc (Q' : ℝ) * (integerLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((hQIndep n k q J * weightedDegree2 (ackermannBound2 n k τ) U : ℕ) : ℝ) * Real.log q) ≤ Q' * (k ^ 2 + J / count6) :=
        mul_le_mul_of_nonneg_left hLogDiff (Nat.cast_nonneg _)
    _ = Q' * k ^ 2 + Q' * (J / count6) := by ring
    _ ≤ J + J := add_le_add hQkLe hMulLe33
    _ ≤ weightDenominator k * J := by unfold weightDenominator; push_cast; nlinarith

theorem extended_coordinate_height_bounds : extendedCoordHeightBounds := by
  intro ι κ φ _ _ _ n s k hι _ _ hn hnk _ count6 Q' J z ρ u g τ γ q hIndexJ hQ hC hq hqLe8 l
  have hk : 1 ≤ k := by omega
  have hOneLePow19 := hq.one_lt
  obtain ⟨hL, hη, hQLogLe, hQkLe, hEstLast⟩ := log_and_scaled_parameter_bounds hk hIndexJ hOneLePow19 hqLe8
  have hr : (0 : ℝ) < stageCount n k := by
    unfold stageCount; exact_mod_cast Nat.mul_pos (by positivity : 0 < 4 * (n + 1)) (pow_pos (by omega : 0 < k) 2)
  have hIQ := ceil_exp_log_le_scaled_weight (n := n) hk hL hEstLast.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨cast_mul_mul_le_of_mul_le (a := hQIndep n k q J) (b := ackermannBound2 n k τ l) hIQ,
      scaled_sub_le_of_le hk hEstLast.le (log_height_le_rounded_exp_mul_log hL hEstLast.le hr (hz l).1)⟩
  · refine ⟨hIQ, scaled_sub_le_of_le hk hEstLast.le ?_⟩
    show integerLogHeight 1 ≤ (hQIndep n k q J : ℝ) * Real.log q
    have : integerLogHeight 1 = 0 := by simp [integerLogHeight]
    rw [this]; positivity
  · obtain ⟨hU, -⟩ := hu j j.2
    obtain ⟨hUBound17, -, hpos, hHeightLe38⟩ := hU f
    fin_cases a
    · exact eval_coordinate_height_bounds (U := eval z (u j f)) hk hOneLePow19 hpos hHeightLe38 hQLogLe hEstLast.le
    · exact power_coordinate_height_bounds (U := u j f) hk hOneLePow19 hι hL hEstLast.le hr hIQ hQkLe hQ (fun l => (hz l).1) hUBound17 hpos
    · exact remainder_coordinate_height_bounds (U := eval z (u j f)) hk hOneLePow19 hpos hHeightLe38 hη hEstLast.le (hQIndep n k q J)
    · exact quotient_coordinate_height_bounds (U := eval z (u j f)) hk hOneLePow19 hpos hEstLast.le hL hr hη

end ArithmeticCore.E.PositivelyHomogeneous
