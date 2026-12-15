/- Reading edition
Controls degrees and coefficient sums under rational parameter specialization and combines
algebraic independence with growth hypotheses to establish the nonvanishing specialization
bound.
-/

module
public import P.Arithmetic.E.ExceptionalPolynomialTransferStatements

public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open MvPolynomial StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open Fintype (card)

variable {γ : Type} [Fintype γ] {s : ℕ}

private def coeffNorm8 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_eq_sum_of_support_subset11 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    coeffNorm8 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem coeff_norm_add_le11 {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffNorm8 (P + Q) ≤ coeffNorm8 P + coeffNorm8 Q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset11 (P + Q) support_add, coeff_norm_eq_sum_of_support_subset11 P Finset.subset_union_left,
    coeff_norm_eq_sum_of_support_subset11 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeff_norm_sum_le11 {σ ι : Type} (S : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    coeffNorm8 (∑ i ∈ S, P i) ≤ ∑ i ∈ S, coeffNorm8 (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeffNorm8]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_norm_add_le11 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_norm_monomial_le4 {σ : Type} (n : σ →₀ ℕ) (a : ℤ) : coeffNorm8 (monomial n a) ≤ a.natAbs := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset11 _ support_monomial_subset]
  simp

private def parameterExponents (m : γ ⊕ Fin s →₀ ℕ) : γ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => m (.inl k)

private def variableExponents (m : γ ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m (.inr i)

private theorem sum_parameter_exponents_le (m : γ ⊕ Fin s →₀ ℕ) :
    ((parameterExponents m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [parameterExponents]

private theorem sum_variable_exponents_le (m : γ ⊕ Fin s →₀ ℕ) :
    ((variableExponents m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [variableExponents]

private def specializeParams6 (c : γ → ℚ) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) ℚ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
private theorem eval_params_vars_eq_aeval_specialize2 {A : Type} [CommRing A] [Algebra ℚ A] (c : γ → ℚ) (x : Fin s → A)
    (p : MvPolynomial (γ ⊕ Fin s) ℤ) : evaluationHom2 (algebraMap ℚ A ∘ c) x p = aeval x (specializeParams6 c p) := by
  have h : evaluationHom2 (algebraMap ℚ A ∘ c) x = (aeval x).toRingHom.comp (specializeParams6 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [evaluationHom2, specializeParams6]
    · rintro (k | i) <;> simp [evaluationHom2, specializeParams6]
  exact RingHom.congr_fun h p

omit [Fintype γ] in
private theorem eval_params_vars_eq_eval_specialize2 (c : γ → ℚ) (t : Fin s → ℚ) (p : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evaluationHom2 c t p = eval t (specializeParams6 c p) := by
  simpa [coe_aeval_eq_eval] using eval_params_vars_eq_aeval_specialize2 c t p

private theorem specialize_params_monomial2 (c : γ → ℚ) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    specializeParams6 c (monomial m a) = monomial (variableExponents m) (aeval c (monomial (parameterExponents m) a)) := by
  rw [specializeParams6, coe_eval₂Hom, eval₂_monomial, aeval_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [parameterExponents, variableExponents, map_prod, map_pow, mul_assoc]

private theorem specialize_params_eq_sum_monomial (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    specializeParams6 c q = ∑ m ∈ q.support, monomial (variableExponents m) (aeval c (monomial (parameterExponents m) (q.coeff m))) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  simp only [specialize_params_monomial2]

open Classical in
private def parameterCoeffPoly (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) : MvPolynomial γ ℤ :=
  ∑ m ∈ q.support, if variableExponents m = α then monomial (parameterExponents m) (q.coeff m) else 0

private theorem coeff_specialize_params_eq_aeval (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) :
    (specializeParams6 c q).coeff α = aeval c (parameterCoeffPoly q α) := by
  classical
  rw [specialize_params_eq_sum_monomial, parameterCoeffPoly, coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial]
  split_ifs <;> simp_all

private theorem total_degree_specialize_params_le (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (specializeParams6 c q).totalDegree ≤ q.totalDegree := by
  rw [specialize_params_eq_sum_monomial]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sum_variable_exponents_le m).trans (le_totalDegree hm))

private theorem bounded_parameter_coeff_poly {e : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : Bounded2 e q) (α : Fin s →₀ ℕ) :
    Bounded2 e (parameterCoeffPoly q α) := by
  classical
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), ?_⟩
  · split_ifs
    · exact (totalDegree_monomial_le _ _).trans ((sum_parameter_exponents_le m).trans ((le_totalDegree hm).trans hq.1))
    · simp
  · refine (coeff_norm_sum_le11 _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans hq.2)
    split_ifs
    · exact coeff_norm_monomial_le4 _ _
    · simp [coeffNorm8]

omit [Fintype γ] in
private theorem eval_coeff_poly_eq_zero_of_coeffs {c : γ → ℚ} {t : Fin s → ℚ} (ϑ : ℚ)
    {p : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : ∀ k, evaluationHom2 c t (p.coeff k) = 0) : evalCoeffPoly c t ϑ p = 0 := by
  simp [evalCoeffPoly, Polynomial.eval₂_eq_sum_range, h]

omit [Fintype γ] in
private theorem eval_params_vars_eq_zero_of_independent2 {K : Type} [Field K] [CharZero K] {c : γ → ℚ} {T : Fin s → K}
    (hT : AlgebraicIndependent ℚ T) (t : Fin s → ℚ) {p : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hp : evaluationHom2 (algebraMap ℚ K ∘ c) T p = 0) : evaluationHom2 c t p = 0 := by
  rw [eval_params_vars_eq_aeval_specialize2] at hp
  rw [eval_params_vars_eq_eval_specialize2, (map_eq_zero_iff _ hT).mp hp, map_zero]

private theorem mul_one_add_le_admissible_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b * (1 + b) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h2 : 2 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
  calc b * (1 + b) ≤ (a + b + 2) * (a + b + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (a + b + 2) ^ 2 := (sq _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h2

theorem nonvanishing_specialization_assembly : NonvanishingSpecializationAssembly := by
  intro a G hG hinv hquot γ _ s g W f c H K _ _ T Θ t ϑ hγ hWAux hW hf hH hc hT hRootsSpec hMin hThetaAux hEvalW
  obtain ⟨q, b', hq, -, hBSpec, hqb⟩ := hinv g K γ (Fin s) (algebraMap ℚ K ∘ c) T Θ W f hWAux hW hf hRootsSpec hMin hThetaAux
  by_cases hZero28 : evalCoeffPoly c t ϑ f = 0
  swap
  · exact Or.inr hZero28
  left
  set R := Polynomial.C q - b' * f with hR
  have hModDiv := Polynomial.modByMonic_add_div R W
  have hEvalR : evalCoeffPoly (algebraMap ℚ K ∘ c) T Θ R = 0 := by
    simp only [evalCoeffPoly, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hqb ⊢
    rw [hqb, sub_self]
  have hEvalMod : evalCoeffPoly (algebraMap ℚ K ∘ c) T Θ (R %ₘ W) = 0 := by
    rw [← hModDiv] at hEvalR
    simp only [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hEvalR hRootsSpec ⊢
    rwa [hRootsSpec, zero_mul, add_zero] at hEvalR
  have hRemCoeffs := hMin (R %ₘ W) (Polynomial.degree_modByMonic_lt R hWAux) hEvalMod
  have hEvalRemBase : evalCoeffPoly c t ϑ (R %ₘ W) = 0 :=
    eval_coeff_poly_eq_zero_of_coeffs ϑ fun k => eval_params_vars_eq_zero_of_independent2 hT t (hRemCoeffs k)
  have hqt : evaluationHom2 c t q = 0 := by
    have hEvalRBase : evalCoeffPoly c t ϑ R = 0 := by
      rw [← hModDiv]
      simp only [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hEvalRemBase hEvalW ⊢
      rw [hEvalRemBase, hEvalW, zero_mul, add_zero]
    simp only [evalCoeffPoly, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hEvalRBase hZero28
    rwa [hZero28, mul_zero, sub_zero] at hEvalRBase
  have hLeG : ∀ b, b ≤ G b := fun b => le_trans (Nat.le_mul_of_pos_right b (by omega)) (mul_one_add_le_admissible_growth hG b)
  have hB : G (G g) * (1 + g) ≤ G^[3] g :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((hLeG g).trans (hLeG (G g))) 1)) (mul_one_add_le_admissible_growth hG _)
  have hsum : ∑ l, ht (c l) ≤ g * H := by
    refine (Finset.sum_le_sum fun l _ => hc l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have hGProductLeIterate : (G (G g) : ℝ) * (1 + g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hB
  refine ⟨specializeParams6 c q, fun h0 => hBSpec ?_, ?_, fun α => ?_, ?_⟩
  · rw [eval_params_vars_eq_aeval_specialize2, h0, map_zero]
  · exact (total_degree_specialize_params_le c q).trans (hq.1.trans ((hLeG _).trans (hLeG _)))
  · have hQ : QuotOfSize2 (G g) c (aeval c (parameterCoeffPoly q α)) :=
      ⟨parameterCoeffPoly q α, 1, bounded_parameter_coeff_poly hq α, by simp [Bounded2, Nat.one_le_two_pow], by simp, by simp⟩
    rw [coeff_specialize_params_eq_aeval]
    refine (hquot (G g) ℚ γ c _ hQ).trans ?_
    calc (G (G g) : ℝ) * (1 + ∑ l, ht (c l)) ≤ G (G g) * ((1 + g) * H) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (G g) * (1 + g)) * H := by ring
      _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right hGProductLeIterate (by linarith)
  · rw [← eval_params_vars_eq_eval_specialize2]
    exact hqt

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
