/- Reading edition
Establishes polynomial growth bounds, linearity of evaluation and a lower bound for
normalized coordinate norms, then combines these estimates with three auxiliary
hypotheses.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2

variable {n : ℕ}

private lemma norm_sq_nonneg4 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm_coord_le_one_add_sq_norm2 (ξ : ComplexVec n) (j : Fin n) : ‖ξ j‖ ≤ 1 + normSq2 ξ := by
  have h : ‖ξ j‖ ^ 2 ≤ normSq2 ξ :=
    Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖ξ j‖ - 1)]

private lemma exists_polynomial_eval_growth_bound (P : MvPolynomial (Fin n) ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ξ : ComplexVec n, ‖MvPolynomial.eval ξ P‖ ≤ c * (1 + normSq2 ξ) ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h1 : 1 ≤ 1 + normSq2 ξ := le_add_of_nonneg_right (norm_sq_nonneg4 ξ)
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + normSq2 ξ) ^ d i :=
        by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_coord_le_one_add_sq_norm2 ξ i) _
    _ = (1 + normSq2 ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + normSq2 ξ) ^ P.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

private lemma eval_params_vars_smul (c : ℂ) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : ComplexVec n × ℂ) :
    evalAt4 (c • S) p = c * evalAt4 S p := by
  have : c • S = Polynomial.C (MvPolynomial.C c) * S := by
    ext1 d
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [this, evalAt4, evalAt4, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]

private lemma eval_params_vars_sum_smul {k : ℕ} (c : Fin k → ℂ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ))
    (p : ComplexVec n × ℂ) : evalAt4 (∑ i, c i • S i) p = ∑ i, c i * evalAt4 (S i) p := by
  rw [evalAt4, Polynomial.eval₂_finsetSum]
  exact Finset.sum_congr rfl fun i _ => eval_params_vars_smul (c i) (S i) p

private lemma one_le_sq_norm_normalized_coords (Z : PeriodRepresentation n) {N e : ℕ}
    {X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hX : X 0 = Polynomial.C (Z.additional_joint_input_proof ^ e))
    {p : ComplexVec n × ℂ} (hp : p ∈ Z.periodPoints2) : 1 ≤ normSq2 (Z.ratio_const_of_sq_eq X e p) := by
  have h0 : Z.ratio_const_of_sq_eq X e p 0 = 1 := by
    rw [PeriodRepresentation.ratio_const_of_sq_eq, hX, evalAt4, Polynomial.eval₂_C, map_pow]
    exact div_self (pow_ne_zero _ hp.2)
  have := Finset.single_le_sum (f := fun i => ‖Z.ratio_const_of_sq_eq X e p i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ 0)
  simpa [normSq2, h0] using this

theorem period_growth_of_auxiliary_estimates : PointwiseConclusionStep := by
  intro hSeq hAssume hStripGrowth2 n N e b Z X w a A hn ha hXZero hw hWlEq C
  obtain ⟨a₀, ha₀⟩ := hSeq n Z w hn hw
  obtain ⟨τ, hτ, hTauSpec⟩ := ha₀ C
  obtain ⟨e₀, he₀⟩ := hStripGrowth2 n Z
  obtain ⟨E, E', hE⟩ := hAssume n N e a₀ Z X hXZero
  obtain ⟨c, -, hc⟩ := exists_polynomial_eval_growth_bound (Z.additional_joint_input_proof ^ e₀)
  set D := (Z.additional_joint_input_proof ^ e₀).totalDegree
  refine ⟨τ, hτ, E' + 2 * D, ?_⟩
  filter_upwards [hTauSpec] with m hm
  obtain ⟨k, h, hk, hh, hind⟩ := hm
  set j := ⌈(m : ℝ) * (a + τ)⌉₊
  have key : ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) ℂ), S.natDegree < Z.eqn.natDegree ∧
      (∀ p ∈ Z.periodPoints2, evalAt4 S p =
        MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ e₀ * (MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ E * h i p)) ∧
      ∃ B : ℝ, ∀ p ∈ Z.periodPoints2, ‖evalAt4 S p‖ ^ 2 * normSq2 (Z.ratio_const_of_sq_eq X e p) ^ (b * m) ≤
        B * (1 + normSq2 p.1) ^ (j + (E' + 2 * D)) := by
    intro i
    obtain ⟨hhEq, hsq⟩ := hh i
    obtain ⟨B, hB⟩ := hE (h i) (fun p => m * w p + τ * m * Real.log (1 + normSq2 p.1)) (b * m) j
      (m * A) hhEq hsq (fun p hp => by
        have hL : 0 ≤ Real.log (1 + normSq2 p.1) := Real.log_nonneg (by linarith [norm_sq_nonneg4 p.1])
        have h1 := mul_le_mul_of_nonneg_left (hWlEq p hp) (Nat.cast_nonneg (α := ℝ) m)
        have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((m : ℝ) * (a + τ))) hL
        push_cast
        nlinarith [h1, h2])
    have hDE : Z.isHolomorphicOnBranches fun p => MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ E * h i p := by
      intro U t ht
      exact (((AnalyticOnNhd.eval_mvPolynomial Z.additional_joint_input_proof).differentiableOn.mono (subset_univ U)).pow
        E).mul (hhEq U t ht)
    obtain ⟨S, hSMem, hS⟩ := he₀ _ hDE ⟨max B 0 + 1, j + E', fun p hp => by
      have hR : 1 ≤ normSq2 (Z.ratio_const_of_sq_eq X e p) ^ (b * m) := one_le_pow₀ (one_le_sq_norm_normalized_coords Z hXZero hp)
      have hP : 1 ≤ (1 + normSq2 p.1) ^ (j + E') :=
        one_le_pow₀ (le_add_of_nonneg_right (norm_sq_nonneg4 p.1))
      have hBp := hB p hp
      set x := ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ E * h i p‖
      have hx : x ^ 2 ≤ max B 0 * (1 + normSq2 p.1) ^ (j + E') := by
        calc x ^ 2 ≤ x ^ 2 * normSq2 (Z.ratio_const_of_sq_eq X e p) ^ (b * m) := le_mul_of_one_le_right (sq_nonneg _) hR
          _ ≤ B * (1 + normSq2 p.1) ^ (j + E') := hBp
          _ ≤ max B 0 * (1 + normSq2 p.1) ^ (j + E') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      nlinarith [sq_nonneg (x - 1)]⟩
    refine ⟨S, hSMem, hS, c ^ 2 * max B 0, fun p hp => ?_⟩
    have hBp := hB p hp
    have hcp := hc p.1
    rw [map_pow] at hcp
    have hR : 0 ≤ normSq2 (Z.ratio_const_of_sq_eq X e p) ^ (b * m) := pow_nonneg (norm_sq_nonneg4 _) _
    have hQ : 0 ≤ (1 + normSq2 p.1) := by linarith [norm_sq_nonneg4 p.1]
    rw [hS p hp, norm_mul, mul_pow, mul_assoc]
    calc ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ e₀‖ ^ 2 *
          (‖MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ E * h i p‖ ^ 2 * normSq2 (Z.ratio_const_of_sq_eq X e p) ^ (b * m))
        ≤ (c * (1 + normSq2 p.1) ^ D) ^ 2 * (max B 0 * (1 + normSq2 p.1) ^ (j + E')) := by
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcp 2)
            (hBp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (by positivity) (by positivity)
      _ = c ^ 2 * max B 0 * (1 + normSq2 p.1) ^ (j + (E' + 2 * D)) := by ring
  choose S hSMem hTerm5 hLambdaSpec using key
  refine ⟨k, S, hk, ?_, fun i => ⟨hSMem i, hLambdaSpec i⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hSumZero : ∀ p ∈ Z.periodPoints2, ∑ i, g i * h i p = 0 := by
    intro p hp
    have h0 := congrArg (fun T => evalAt4 T p) hg
    simp only [eval_params_vars_sum_smul] at h0
    have hz : evalAt4 (0 : Polynomial (MvPolynomial (Fin n) ℂ)) p = 0 := by
      simp [evalAt4]
    rw [hz] at h0
    have hΔ : MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ e₀ * MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ E ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.2) (pow_ne_zero _ hp.2)
    have : MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ e₀ * MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ E *
        ∑ i, g i * h i p = 0 := by
      rw [Finset.mul_sum, ← h0]
      exact Finset.sum_congr rfl fun i _ => by rw [hTerm5 i p hp]; ring
    exact (mul_eq_zero.mp this).resolve_left hΔ
  intro i
  exact congrFun (hind g hSumZero) i

end ArithmeticCore.Hyperbolic2
