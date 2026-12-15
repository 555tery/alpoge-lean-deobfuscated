/- Reading edition
Computes the scaling degrees of the value frame and combines degree, norm and
integrability bounds to establish the rescaling step.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.Log2

variable {N n : ℕ}

private lemma eval_smul_of_homogeneous29 {p : MvPolynomial (Fin N) ℂ} {m : ℕ} (hp : p.IsHomogeneous m) (a : ℂ)
    (y : ComplexVec N) : MvPolynomial.eval (a • y) p = a ^ m * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegBound34 : ∑ i ∈ d.support, d i = m := by
    have h := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hDegBound34]
  ring

private lemma cone_mem_smul (C : Cone N n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) {a : ℂ} (ha : a ≠ 0) :
    a • y ∈ C.periodPoints2 := by
  refine ⟨smul_ne_zero ha hy.1, fun j => ?_⟩
  obtain ⟨e, he⟩ := C.homogeneous j
  rw [eval_smul_of_homogeneous29 he, hy.2 j, mul_zero]

private def frameDegree (C : Pair N n) : Fin (n + 1) → ℕ := Fin.cons (C.k + 1) fun _ => C.e + C.k

private lemma frame_degree_le (C : Pair N n) (b : Fin (n + 1)) : frameDegree C b ≤ C.e + C.k + 1 := by
  refine Fin.cases ?_ (fun j => ?_) b <;> simp [frameDegree]

private lemma value_frame_smul (C : Pair N n) (a : ℂ) (y : ComplexVec N) (c : Fin n → ComplexVec C.R) (b : Fin (n + 1)) :
    C.valueFrame (a • y) c b = a ^ frameDegree C b • C.valueFrame y c b := by
  refine Fin.cases ?_ (fun j => ?_) b
  · funext l
    simp [Pair.valueFrame, frameDegree, eval_smul_of_homogeneous29 (C.degrees.2.2 l)]
  · funext l
    have h : ∀ i, MvPolynomial.eval (a • y) (C.value i l) = a ^ (C.e + C.k) * MvPolynomial.eval y (C.value i l) :=
      fun i => eval_smul_of_homogeneous29 (C.degrees.2.1 i l) a y
    simp only [Pair.valueFrame, frameDegree, Fin.cons_succ, evalFieldCombination, Pi.smul_apply, smul_eq_mul, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private lemma norm_dot_product_le (v w : ComplexVec N) : ‖v ⬝ᵥ w‖ ≤ N * ‖v‖ * ‖w‖ := by
  calc ‖v ⬝ᵥ w‖ ≤ ∑ i, ‖v i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖v‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = N * ‖v‖ * ‖w‖ := by simp [mul_assoc]

private lemma function_bound_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (hf : isBoundedAnalyticDisk T f) (h : T ≤ T') : isBoundedAnalyticDisk T' f :=
  ⟨hf.1, fun z hz => (hf.2.1 z hz).trans h, hf.2.2.trans h⟩

private lemma continuousOn_deriv_norm_sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall (0 : ℂ) 1) := fun z hz =>
  ((hf z hz).deriv.continuousAt.norm.pow 2).continuousWithinAt

private lemma integrableOn_ball_of_continuousOn {g : ℂ → ℝ} (hg : ContinuousOn g (closedBall (0 : ℂ) 1)) :
    IntegrableOn g (ball (0 : ℂ) 1) :=
  (hg.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

theorem rescale3 : HeightEstimates3 := by
  intro N n C T
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 1 (N * T ^ 2) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = C.e + C.k + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = D * K ^ (D + 1) * N * T ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Q + K ^ D := ⟨_, rfl⟩
  refine ⟨T + K ^ D * T + 9 * P ^ 2 * T, ?_⟩
  intro X c L η B M B' M' hLeftAux hη _ hY
  have hT : 0 ≤ T := (norm_nonneg _).trans (hLeftAux.2.1.2.1 0 (mem_closedBall_self zero_le_one))
  have hK1 : 1 ≤ K := hK ▸ le_max_left _ _
  have hK2 : (N : ℝ) * T ^ 2 ≤ K := hK ▸ le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hTBound : 0 ≤ (N : ℝ) * T := by positivity
  have hQNonneg : 0 ≤ Q := hQ ▸ by positivity
  have hDerivEval : 0 ≤ K ^ D := pow_nonneg hK0 D
  have hP0 : 0 ≤ P := hP ▸ add_nonneg hQNonneg hDerivEval
  have hT' : T ≤ T + K ^ D * T + 9 * P ^ 2 * T := by
    have := mul_nonneg hDerivEval hT
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 9 * P ^ 2) hT
    linarith
  obtain ⟨ν, hν⟩ : ∃ ν : ℂ → ℂ, ν = fun z => exp (-η z) := ⟨_, rfl⟩
  have hXEq4 : X = fun z => ν z • (exp (η z) • X z) := by
    funext z
    rw [hν, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
  have hNuAnalytic : AnalyticOnNhd ℂ ν (closedBall 0 1) := fun z hz => hν ▸ (hη z hz).neg.cexp
  have hM : ∀ z ∈ closedBall (0 : ℂ) 1, ‖M' z 0‖ ≤ T := fun z hz =>
    (norm_le_pi_norm (M' z) 0).trans (hY.2.2.2.2.1 z hz)
  have hDual : ∀ z ∈ closedBall (0 : ℂ) 1, M' z 0 ⬝ᵥ (exp (η z) • X z) = 1 := fun z hz => by
    simpa using (hY.1 z hz).2 0 0
  have hNuDot : ∀ z ∈ closedBall (0 : ℂ) 1, ν z = M' z 0 ⬝ᵥ X z := fun z hz => by
    have h := hDual z hz
    rw [dotProduct_smul, smul_eq_mul] at h
    simp only [hν]
    rw [← mul_one (exp (-η z)), ← h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  have hNormLe8 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖ν z‖ ≤ K := fun z hz => by
    rw [hNuDot z hz]
    refine (norm_dot_product_le _ _).trans (le_trans ?_ hK2)
    have h2 : ‖X z‖ ≤ T := hLeftAux.2.1.2.1 z hz
    calc (N : ℝ) * ‖M' z 0‖ * ‖X z‖ ≤ N * T * T := by gcongr; exact hM z hz
      _ = N * T ^ 2 := by ring
  have hNuBound5 : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv ν z‖ ≤
      K * N * T * (‖deriv X z‖ + ‖deriv (fun z => exp (η z) • X z) z‖) := by
    intro z hz
    have hZClosed : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hYBound7 : DifferentiableAt ℂ (fun z => exp (η z) • X z) z := (hY.2.1.1 z hZClosed).differentiableAt
    have hX' : deriv X z = ν z • deriv (fun z => exp (η z) • X z) z + deriv ν z • (exp (η z) • X z) := by
      have h : deriv X z = deriv (fun z => ν z • (exp (η z) • X z)) z := by rw [← hXEq4]
      exact h.trans (deriv_smul (hNuAnalytic z hZClosed).differentiableAt hYBound7)
    have h := congrArg (fun v => M' z 0 ⬝ᵥ v) hX'
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hDual z hZClosed, mul_one] at h
    have hE : deriv ν z = M' z 0 ⬝ᵥ deriv X z - ν z * (M' z 0 ⬝ᵥ deriv (fun z => exp (η z) • X z) z) := by
      rw [h]; ring
    rw [hE]
    calc _ ≤ ‖M' z 0 ⬝ᵥ deriv X z‖ + ‖ν z‖ * ‖M' z 0 ⬝ᵥ deriv (fun z => exp (η z) • X z) z‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ N * T * ‖deriv X z‖ + K * (N * T * ‖deriv (fun z => exp (η z) • X z) z‖) := by
          gcongr
          · exact (norm_dot_product_le _ _).trans (by gcongr; exact hM z hZClosed)
          · exact hNormLe8 z hZClosed
          · exact (norm_dot_product_le _ _).trans (by gcongr; exact hM z hZClosed)
      _ ≤ K * N * T * (‖deriv X z‖ + ‖deriv (fun z => exp (η z) • X z) z‖) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hK1) (mul_nonneg hTBound (norm_nonneg (deriv X z)))]
  have hPowBound8 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ m ≤ D, ‖ν z‖ ^ m ≤ K ^ D := fun z hz m hm =>
    (pow_le_pow_left₀ (norm_nonneg _) (hNormLe8 z hz) m).trans (pow_le_pow_right₀ hK1 hm)
  have hDegBound34 : ∀ a, frameDegree C a ≤ D := fun a => hD ▸ frame_degree_le C a
  have haAux2 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, AnalyticAt ℂ (fun x => L x a) z := fun z hz a =>
    (analyticAt_pi_iff (f := fun a x => L x a)).mp (hLeftAux.2.2.2.1 z hz) a
  refine ⟨fun z a => ν z ^ frameDegree C a • L z a, fun z hz => ⟨?_, fun a b => ?_⟩, function_bound_mono hY.2.1 hT',
    function_bound_mono hLeftAux.2.2.1 hT', ?_, ?_, ?_⟩
  · exact cone_mem_smul C.toCone (hLeftAux.1 z hz).1 (Complex.exp_ne_zero _)
  · rw [value_frame_smul, smul_dotProduct, dotProduct_smul, (hLeftAux.1 z hz).2 a b]
    split_ifs with hab
    · subst hab
      simp only [hν, smul_eq_mul, mul_one, ← mul_pow, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_pow]
    · simp
  · exact fun z hz => AnalyticAt.pi (f := fun a x => ν x ^ frameDegree C a • L x a)
      fun a => ((hNuAnalytic z hz).pow _).smul (haAux2 z hz a)
  · intro z hz
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    rw [norm_smul, norm_pow]
    calc ‖ν z‖ ^ frameDegree C a * ‖L z a‖ ≤ K ^ D * T :=
          mul_le_mul (hPowBound8 z hz _ (hDegBound34 a)) ((norm_le_pi_norm (L z) a).trans (hLeftAux.2.2.2.2.1 z hz))
            (norm_nonneg _) hDerivEval
      _ ≤ T + K ^ D * T + 9 * P ^ 2 * T := by
          have := mul_nonneg (by positivity : (0 : ℝ) ≤ 9 * P ^ 2) hT
          linarith
  · have hPoint4 : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (fun z a => ν z ^ frameDegree C a • L z a) z‖ ^ 2 ≤
        3 * P ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv (fun z => exp (η z) • X z) z‖ ^ 2 + ‖deriv L z‖ ^ 2) := by
      intro z hz
      have hZClosed : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      have hDerivative : HasDerivAt (fun z a => ν z ^ frameDegree C a • L z a) (fun a => ν z ^ frameDegree C a •
          deriv L z a + ((frameDegree C a : ℂ) * ν z ^ (frameDegree C a - 1) * deriv ν z) • L z a) z :=
        hasDerivAt_pi.2 fun a => ((hNuAnalytic z hZClosed).differentiableAt.hasDerivAt.pow (frameDegree C a)).smul
          (hasDerivAt_pi.1 (hLeftAux.2.2.2.1 z hZClosed).differentiableAt.hasDerivAt a)
      set x := ‖deriv X z‖
      set y := ‖deriv (fun z => exp (η z) • X z) z‖
      set l := ‖deriv L z‖
      have hx : 0 ≤ x := norm_nonneg _
      have hy : 0 ≤ y := norm_nonneg _
      have hl : 0 ≤ l := norm_nonneg _
      have hbound : ‖deriv (fun z a => ν z ^ frameDegree C a • L z a) z‖ ≤ P * (x + y + l) := by
        rw [hDerivative.deriv]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
        have e1 : (frameDegree C a : ℝ) * ‖ν z‖ ^ (frameDegree C a - 1) ≤ D * K ^ D :=
          mul_le_mul (by exact_mod_cast hDegBound34 a) (hPowBound8 z hZClosed _ (by have := hDegBound34 a; omega)) (by positivity)
            (by positivity)
        have e2 : ‖deriv ν z‖ * ‖L z a‖ ≤ K * N * T * (x + y) * T :=
          mul_le_mul (hNuBound5 z hz) ((norm_le_pi_norm (L z) a).trans (hLeftAux.2.2.2.2.1 z hZClosed)) (norm_nonneg _)
            ((norm_nonneg _).trans (hNuBound5 z hz))
        have e3 : ‖ν z‖ ^ frameDegree C a * ‖deriv L z a‖ ≤ K ^ D * l :=
          mul_le_mul (hPowBound8 z hZClosed _ (hDegBound34 a)) (norm_le_pi_norm (deriv L z) a) (norm_nonneg _) hDerivEval
        have hEstimate12 : (frameDegree C a : ℝ) * ‖ν z‖ ^ (frameDegree C a - 1) * (‖deriv ν z‖ * ‖L z a‖) ≤
            D * K ^ D * (K * N * T * (x + y) * T) :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
        have hRelBound : (D : ℝ) * K ^ D * (K * N * T * (x + y) * T) = Q * (x + y) := by
          rw [hQ, pow_succ]; ring
        calc _ ≤ ‖ν z ^ frameDegree C a • deriv L z a‖ +
              ‖((frameDegree C a : ℂ) * ν z ^ (frameDegree C a - 1) * deriv ν z) • L z a‖ := norm_add_le _ _
          _ = ‖ν z‖ ^ frameDegree C a * ‖deriv L z a‖ +
              (frameDegree C a : ℝ) * ‖ν z‖ ^ (frameDegree C a - 1) * (‖deriv ν z‖ * ‖L z a‖) := by
            simp only [norm_smul, norm_mul, norm_pow, Complex.norm_natCast]; ring
          _ ≤ K ^ D * l + Q * (x + y) := by linarith
          _ ≤ P * (x + y + l) := by
            rw [hP]; nlinarith [mul_nonneg hQNonneg hl, mul_nonneg hDerivEval (add_nonneg hx hy)]
      have hs : (x + y + l) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + l ^ 2) := by
        nlinarith [sq_nonneg (x - y), sq_nonneg (y - l), sq_nonneg (x - l)]
      calc _ ≤ (P * (x + y + l)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = P ^ 2 * (x + y + l) ^ 2 := by ring
        _ ≤ P ^ 2 * (3 * (x ^ 2 + y ^ 2 + l ^ 2)) := mul_le_mul_of_nonneg_left hs (sq_nonneg P)
        _ = _ := by ring
    have hiX := integrableOn_ball_of_continuousOn (continuousOn_deriv_norm_sq hLeftAux.2.1.1)
    have hIntegrable15 := integrableOn_ball_of_continuousOn (continuousOn_deriv_norm_sq hY.2.1.1)
    have hiBound := integrableOn_ball_of_continuousOn (continuousOn_deriv_norm_sq hLeftAux.2.2.2.1)
    calc _ ≤ ∫ z in ball (0 : ℂ) 1,
          3 * P ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv (fun z => exp (η z) • X z) z‖ ^ 2 + ‖deriv L z‖ ^ 2) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (((hiX.add hIntegrable15).add hiBound).const_mul _)
          ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hPoint4))
      _ = 3 * P ^ 2 * ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) +
          (∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (η z) • X z) z‖ ^ 2) +
          ∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) := by
        have hIntegrableSum : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv (fun z => exp (η z) • X z) z‖ ^ 2)
            (ball (0 : ℂ) 1) := hiX.add hIntegrable15
        rw [integral_const_mul, integral_add hIntegrableSum hiBound, integral_add hiX hIntegrable15]
      _ ≤ 3 * P ^ 2 * (T + T + T) := by
        gcongr
        · exact hLeftAux.2.1.2.2
        · exact hY.2.1.2.2
        · exact hLeftAux.2.2.2.2.2
      _ ≤ T + K ^ D * T + 9 * P ^ 2 * T := by
        have := mul_nonneg hDerivEval hT
        nlinarith

end ArithmeticCore.Hyperbolic2.Log2
