/- Reading edition
Uses linear independence of complex coefficients over the base field to extract individual
algebraic witnesses from a weighted bound on a polynomial sum.
-/

import P.Hyperbolicity.H.HyperbolicProofDependencyChain
import P.Hyperbolicity.W.WeightedPolynomialSectionDescentPart2

noncomputable section

open MvPolynomial ArithmeticCore.Hyperbolic2.WeightedBoundDescent

namespace ArithmeticCore.Hyperbolic2.Log2.WeightedBoundDescent

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {t : K} {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n}

theorem witness_of_independent_weighted_sum {M : ℕ} {x : Fin (M + 1) → K} {C : Pair (M + 1) n}
    {u : PeriodFrame C Z} (hPenultimate2 : DominationOfLinearCombinationBound) (hL : RepresentsModelCoordinates x ξ t Δ u) {m : ℕ}
    (c : Fin m → ℂ) (hc : LinearIndependent k c)
    (F : Fin m → Polynomial (MvPolynomial (Fin n) k)) (E j : ℕ) (B : ℝ)
    (hb : ∀ p ∈ Z.periodPoints2,
      ‖∑ a, c a * evalAtPointHom p (F a)‖ ^ 2 * normSq2 (Z.ratio_const_of_sq_eq u.num 1 p) ^ E ≤ B * (1 + normSq2 p.1) ^ j)
    (a : Fin m) : CoordinateDomination k x ξ E j (evalPolynomialAtParams ξ t (F a)) := by
  obtain ⟨hDataZ, hX⟩ := hL
  choose X hEvalEq20 hXEq2 using hX
  intro b
  have hDom := hPenultimate2 k K (Fin (n + 1)) (Fin m) n ξ t Δ Z c (fun a => F a * X b ^ E)
    (fun l => Polynomial.C (Δ ^ E * augmentedVariables l ^ j)) (B * ((n : ℝ) + 1) ^ j) hDataZ hc ?_ a
  · refine dominates_cancel_common_factor (pow_ne_zero E (aeval_denominator_ne_zero hDataZ)) ?_
    have hg : (fun l => evalPolynomialAtParams ξ t (Polynomial.C (Δ ^ E * augmentedVariables l ^ j))) =
        fun l => aeval ξ Δ ^ E * (Fin.cons 1 ξ : Fin (n + 1) → K) l ^ j := by
      funext l
      rw [fraction_value_C, map_mul, map_pow, map_pow, aeval_augmentedVariables]
    have hf : evalPolynomialAtParams ξ t (F a * X b ^ E) = evalPolynomialAtParams ξ t (F a) * x b ^ E * aeval ξ Δ ^ E := by
      rw [← residue_hom_eq_fraction_value, map_mul, map_pow, residue_hom_eq_fraction_value, residue_hom_eq_fraction_value, hXEq2 b]
      ring
    rw [hg, hf] at hDom
    exact hDom
  · intro p hp
    set D := eval p.1 Z.additional_joint_input_proof
    have hD : D ≠ 0 := hp.2
    have hEvalX : evalAtPointHom p (X b) = Z.ratio_const_of_sq_eq u.num 1 p b * D := by
      rw [point_eval_eq_eval_complexification, ← hEvalEq20 b]
      simp only [PeriodRepresentation.ratio_const_of_sq_eq, pow_one, D]
      exact (div_mul_cancel₀ _ hD).symm
    have hsum : ∑ a, c a * evalAt4 (complexifyPolynomial (F a * X b ^ E)) p =
        (∑ a, c a * evalAtPointHom p (F a)) * (Z.ratio_const_of_sq_eq u.num 1 p b * D) ^ E := by
      simp only [← point_eval_eq_eval_complexification, map_mul, map_pow, hEvalX, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hG : (fun l => evalAt4 (complexifyPolynomial (Polynomial.C (Δ ^ E * augmentedVariables l ^ j))) p) =
        fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j := by
      funext l
      rw [← point_eval_eq_eval_complexification, point_eval_C_eq_eval_map, map_mul, map_pow, map_pow, ← hDataZ.1, map_mul, map_pow,
        map_pow, eval_map_augmentedVariables]
    rw [hsum, hG]
    set σ := ∑ a, c a * evalAtPointHom p (F a)
    set Y := Z.ratio_const_of_sq_eq u.num 1 p
    have hn : normSq2 (fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j) =
        (‖D‖ ^ 2) ^ E * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
      simp only [normSq2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      ring
    have hl : ‖σ * (Y b * D) ^ E‖ ^ 2 = ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E := by
      rw [norm_mul, norm_pow, norm_mul]
      ring
    rw [hn, hl]
    have hTotalBound : ‖Y b‖ ^ 2 ≤ normSq2 Y :=
      Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
    have hpos : 0 < (1 + normSq2 p.1) ^ j := by
      have : 0 ≤ normSq2 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hB : 0 ≤ B := by
      by_contra hneg
      have : B * (1 + normSq2 p.1) ^ j < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
      have : 0 ≤ ‖σ‖ ^ 2 * normSq2 Y ^ E := by
        have : 0 ≤ normSq2 Y := Finset.sum_nonneg fun _ _ => by positivity
        positivity
      linarith [hb p hp]
    have h1 : ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ B * (((n : ℝ) + 1) ^ j *
        ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) :=
      calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ ‖σ‖ ^ 2 * normSq2 Y ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTotalBound E) (by positivity)
        _ ≤ B * (1 + normSq2 p.1) ^ j := hb p hp
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_sq_norm_pow_le_coord_sum p.1 j) hB
    calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E
        ≤ B * (((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) *
            (‖D‖ ^ 2) ^ E :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

end ArithmeticCore.Hyperbolic2.Log2.WeightedBoundDescent

namespace ArithmeticCore.Hyperbolic2.Log2

open WeightedBoundDescent in
theorem weighted_bound_descent_step : TowerHeightBound := by
  intro hPenultimate2 k K _ _ _ _ n M x C ξ t Δ Z u E j r S hL hS hbound
  obtain ⟨m, c, F, hc, hSAux5, hFc⟩ := exists_indep_scalar_decomposition k S
  have hDataZ := hL.1
  set d := Z.eqn.natDegree
  have hdeg : ∀ i a, F i a ∈ Polynomial.degreeLT (MvPolynomial (Fin n) k) d := by
    intro i a
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro N hN
    exact hFc i a N (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hbound i).1 hN))
  let A : Set (Polynomial (MvPolynomial (Fin n) k)) :=
    Set.range fun ia : Fin r × Fin m => F ia.1 ia.2
  have hinj : ∀ Q ∈ Submodule.span k A, evalPolynomialAtParams ξ t Q = 0 → Q = 0 := by
    intro Q hQ h0
    have hQ' : Q ∈ (Polynomial.degreeLT (MvPolynomial (Fin n) k) d).restrictScalars k := by
      refine Submodule.span_le.2 ?_ hQ
      rintro _ ⟨⟨i, a⟩, rfl⟩
      exact hdeg i a
    by_contra hNonzero
    have hlt : Q.natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt hNonzero).2 (Polynomial.mem_degreeLT.1 hQ')
    exact hNonzero (eq_zero_of_low_degree_eval_zero2 hDataZ hlt h0)
  have hSpan : ∀ i, S i ∈ Submodule.span ℂ (complexifyPolynomial '' A) := by
    intro i
    rw [hSAux5 i]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [nested_constant_mul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i a, ⟨(i, a), rfl⟩, rfl⟩)
  obtain ⟨w, hw, hwSpec⟩ := representativeOrZero ξ t A (Set.finite_range _) hinj S hS hSpan
  refine ⟨w, hw, fun a => ?_⟩
  obtain ⟨_, ⟨⟨i, a'⟩, rfl⟩, hwa⟩ := hwSpec a
  rw [hwa]
  obtain ⟨-, B, hB⟩ := hbound i
  refine witness_of_independent_weighted_sum hPenultimate2 hL c hc (F i) E j B (fun p hp => ?_) a'
  have := hB p hp
  rwa [hSAux5 i, eval_complexified_linear_combination] at this

end ArithmeticCore.Hyperbolic2.Log2
