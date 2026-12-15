/- Reading edition
Establishes monotonicity and domination estimates for growth function iterates and jumps,
then combines the supplied algebraic size bounds under a three-step growth hypothesis.
-/

module

public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.Vojta.Size2

variable {G H K : ℕ → ℕ}

private lemma twice_succ_le_growth (hG : Good G) (b : ℕ) : 2 * (b + 1) ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 b
  nlinarith

private lemma iterate_le_iterate_of_le21 (hG : Good G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b :=
  Function.monotone_iterate_of_id_le (fun x => by have := twice_succ_le_growth hG x; simp only [id]; omega) h b

private lemma growth_le_iterate_of_pos (hG : Good G) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) : G b ≤ G^[n] b := by
  simpa using iterate_le_iterate_of_le21 hG hn b

private lemma two_pow_le_iterate_add_one (hG : Good G) (k b : ℕ) : 2 ^ k ≤ G^[k] b + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := twice_succ_le_growth hG (G^[k] b)
    omega

private lemma ninety_nine_pow_le_iterate_ninety_nine (hG : Good G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : 99 ^ i ≤ G^[99] b := by
  have h1 : 99 ^ i ≤ 99 ^ 9 := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : (99 : ℕ) ^ 9 < 2 ^ 99 := by norm_num
  exact Nat.lt_succ_iff.mp ((h1.trans_lt h2).trans_le (two_pow_le_iterate_add_one hG 99 b))

private lemma is_growth_function_iterate_of_pos (hG : Good G) {n : ℕ} (hn : 1 ≤ n) : Good G^[n] :=
  ⟨hG.1.iterate n, fun b => (hG.2 b).trans (growth_le_iterate_of_pos hG hn b)⟩

private lemma iterate_pow_ninety_nine_le_jump (hG : Good G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : G^[99 ^ i] b ≤ jump2 G b :=
  iterate_le_iterate_of_le21 hG (ninety_nine_pow_le_iterate_ninety_nine hG hi b) b

private lemma growth_le_jump (hG : Good G) (b : ℕ) : G b ≤ jump2 G b := by
  simpa using iterate_pow_ninety_nine_le_jump hG (i := 0) (Nat.zero_le 9) b

private lemma is_growth_function_jump (hG : Good G) : Good (jump2 G) :=
  ⟨fun a _ hab => (iterate_le_iterate_of_le21 hG (hG.1.iterate 99 hab) a).trans (hG.1.iterate _ hab),
    fun b => (hG.2 b).trans (growth_le_jump hG b)⟩

private lemma iterate_le_of_pointwise_le (hK : Monotone K) (h : ∀ b, H b ≤ K b) (n b : ℕ) : H^[n] b ≤ K^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hK ih)

private lemma jump_le_of_pointwise_le (hK : Good K) (h : ∀ b, H b ≤ K b) (b : ℕ) : jump2 H b ≤ jump2 K b :=
  (iterate_le_of_pointwise_le hK.1 h _ b).trans (iterate_le_iterate_of_le21 hK (iterate_le_of_pointwise_le hK.1 h 99 b) b)

private lemma lift_iterate_pow_ninety_nine_succ (hG : Good G) (i : ℕ) : Lift G^[99 ^ i] G^[99 ^ (i + 1)] :=
  ⟨is_growth_function_iterate_of_pos hG (Nat.one_le_pow _ _ (by norm_num)), fun b => by rw [← Function.iterate_mul, pow_succ]⟩

theorem assemble_size_bounds_of_three_lifts : SizeEstimatesOfThreeJumps := by
  intro arithmetic independence count dependent indep2 aeval_eval_eq_zero solve2 cramer rank5 quot span simple deriv norm
    card4 base_homogeneous_lift_extraction etale reduceSubspacePreservingImage exists_bounded_monic_relation integral primal G G' hIndexJ
  obtain ⟨hG, hTop⟩ := hIndexJ
  have hJ1 := is_growth_function_jump hG
  have hJ2 := is_growth_function_jump hJ1
  have hGLift := lift_iterate_pow_ninety_nine_succ hG
  have hJLift := lift_iterate_pow_ninety_nine_succ hJ2
  have hIterLift : ∀ j ≤ 9, ∀ i, IteratedLift 1 G^[99 ^ j] (jump2 (jump2 G))^[99 ^ i] := fun j hj i =>
    ⟨is_growth_function_iterate_of_pos hG (Nat.one_le_pow _ _ (by norm_num)), fun b =>
      (jump_le_of_pointwise_le hJ1 (iterate_pow_ninety_nine_le_jump hG hj) b).trans
        (growth_le_iterate_of_pos hJ2 (Nat.one_le_pow _ _ (by norm_num)) b)⟩
  have liftDigit2 : ∀ i ≤ 8, Lift (jump2 (jump2 G))^[99 ^ i] G' := fun i hi =>
    ⟨(hJLift i).1, fun b => ((hJLift i).2 b).trans
      ((iterate_pow_ninety_nine_le_jump hJ2 (by omega) b).trans (hTop b))⟩
  have hLift99 : IteratedLift 1 G^[99 ^ 1] G' :=
    ⟨is_growth_function_iterate_of_pos hG (by norm_num), fun b => (jump_le_of_pointwise_le hJ1 (iterate_pow_ninety_nine_le_jump hG (by norm_num)) b).trans
      ((growth_le_jump hJ2 b).trans (hTop b))⟩
  have hBaseG0 := arithmetic _ _ (hGLift 0)
  have hCountG0 := count _ _ (hGLift 0)
  have hDepG1 := dependent _ _ (hGLift 1) hBaseG0 hCountG0
  have hBaseG2 := arithmetic _ _ (hGLift 2)
  have hIndepG2 := indep2 _ _ (hGLift 2) hDepG1
  have hSections4 : ∀ i, QuotientClosure (jump2 (jump2 G))^[99 ^ i] := fun i =>
    independence _ _ (hIterLift 1 (by norm_num) i) hBaseG0
  have hFinalG3 := reduceSubspacePreservingImage _ _ (hIterLift 3 (by norm_num) 5) hBaseG2 hIndepG2
  have hBaseJ0 := arithmetic _ _ (hJLift 0)
  have hBaseJ1 := arithmetic _ _ (hJLift 1)
  have hShiftCount := count _ _ (hJLift 1)
  have hAuxJ1 := aeval_eval_eq_zero _ _ (hJLift 1)
  have hCramerJ1 := cramer _ _ (hJLift 1) hBaseJ0 (hSections4 1)
  have hBaseJ2 := arithmetic _ _ (hJLift 2)
  have hCountJ2 := count _ _ (hJLift 2)
  have hAuxJ2 := aeval_eval_eq_zero _ _ (hJLift 2)
  have hDepJ2 := dependent _ _ (hJLift 2) hBaseJ1 hShiftCount
  have hSolveJ2 := solve2 _ _ (hJLift 2) hAuxJ1
  have hCramerJ2 := cramer _ _ (hJLift 2) hBaseJ1 (hSections4 2)
  have hRankJ2 := rank5 _ _ (hJLift 2) hBaseJ1 hCramerJ1
  have hBaseJ3 := arithmetic _ _ (hJLift 3)
  have hCountJ3 := count _ _ (hJLift 3)
  have hDepJ3 := dependent _ _ (hJLift 3) hBaseJ2 hCountJ2
  have hSolveJ3 := solve2 _ _ (hJLift 3) hAuxJ2
  have hCramerJ3 := cramer _ _ (hJLift 3) hBaseJ2 (hSections4 3)
  have hRankJ3 := rank5 _ _ (hJLift 3) hBaseJ2 hCramerJ2
  have hQuotJ3 := quot _ _ (hJLift 3) (hSections4 3) hDepJ2 hSolveJ2 hRankJ2
  have hBaseJ4 := arithmetic _ _ (hJLift 4)
  have hCountJ4 := count _ _ (hJLift 4)
  have hSimpleJ4 := simple _ _ (hJLift 4)
  have hDepJ4 := dependent _ _ (hJLift 4) hBaseJ3 hCountJ3
  have hIndepJ4 := indep2 _ _ (hJLift 4) hDepJ3
  have hSolveJ4 := solve2 _ _ (hJLift 4) (aeval_eval_eq_zero _ _ (hJLift 3))
  have hCramerJ4 := cramer _ _ (hJLift 4) hBaseJ3 (hSections4 4)
  have hRankJ4 := rank5 _ _ (hJLift 4) hBaseJ3 hCramerJ3
  have hQuotJ4 := quot _ _ (hJLift 4) (hSections4 4) hDepJ3 hSolveJ3 hRankJ3
  have hCardJ4 := card4 _ _ (hJLift 4) hCountJ3
  have hSpanJ4 := span _ _ (hJLift 4) hBaseJ3 (hSections4 4) hDepJ3 hCramerJ3 hRankJ3 hQuotJ3
  have top := liftDigit2 5 (by norm_num)
  exact ⟨arithmetic _ _ top, independence _ _ hLift99 hBaseG0, dependent _ _ top hBaseJ4 hCountJ4,
    indep2 _ _ top hDepJ4, quot _ _ top (hSections4 5) hDepJ4 hSolveJ4 hRankJ4,
    span _ _ top hBaseJ4 (hSections4 5) hDepJ4 hCramerJ4 hRankJ4 hQuotJ4, simple _ _ top,
    deriv _ _ top hBaseJ4 (hSections4 5) hSimpleJ4, norm _ _ top (hSections4 5),
    etale _ _ top base_homogeneous_lift_extraction hCardJ4,
    integral _ _ top exists_bounded_monic_relation (hSections4 5) hIndepJ4 hSpanJ4 hFinalG3,
    primal _ _ top (hSections4 5) hIndepJ4⟩

end ArithmeticCore.V.Vojta.Size2
