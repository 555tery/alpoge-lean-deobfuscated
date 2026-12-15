/- Reading edition
Applies the chain and quotient rules to express a weighted differential operation through
the updated numerator with one additional power of Δ in the denominator.
-/

import P.Arithmetic.I.IteratedDifferentialNumerators

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

omit [NumberField K] in
private lemma derivation_map_integer_eq_zero (ι : K →+* AlgNumbers) (ApproximableFamily : SaturatedFiltration Ω) (a : 𝓞 K) :
    ApproximableFamily.d ((((algebraMap AlgNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) a) = 0 := by
  simp only [RingHom.comp_apply]
  exact ApproximableFamily.d.map_algebraMap _

omit [NumberField K] in
private lemma derivation_eval_eq_eval_derivative (ι : K →+* AlgNumbers) (ApproximableFamily : SaturatedFiltration Ω) (p : (𝓞 K)[X]) :
    ApproximableFamily.d (eval₂RingHom (((algebraMap AlgNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) ApproximableFamily.t p) =
      eval₂RingHom (((algebraMap AlgNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) ApproximableFamily.t (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial]
    simp only [coe_eval₂RingHom, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, ApproximableFamily.hDOne5,
      derivation_map_integer_eq_zero, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

omit [NumberField K] in
private lemma coeff_derivative_add (P Q : (𝓞 K)[X][X]) : coefficientDerivative (P + Q) = coefficientDerivative P + coefficientDerivative Q := by
  unfold coefficientDerivative
  exact sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [derivative_add])

omit [NumberField K] in
private lemma coeff_derivative_monomial (n : ℕ) (p : (𝓞 K)[X]) : coefficientDerivative (monomial n p) = monomial n (derivative p) := by
  unfold coefficientDerivative
  exact sum_monomial_index _ _ (by simp)

omit [NumberField K] in
private lemma derivation_value_chain_rule (ι : K →+* AlgNumbers) (ApproximableFamily : SaturatedFiltration Ω) (y : Ω) (P : (𝓞 K)[X][X]) :
    ApproximableFamily.d (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y P) = value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (coefficientDerivative P) +
      value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (derivative P) * ApproximableFamily.d y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [value2, eval₂_add, map_add, coeff_derivative_add] at hP hQ ⊢
    rw [hP, hQ]; ring
  | monomial n p =>
    rw [coeff_derivative_monomial, derivative_monomial]
    simp only [value2, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, derivation_eval_eq_eval_derivative, smul_eq_mul,
      nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma value_C_delta_ne_zero (M : ImportedModel K δ Λ) (ι : K →+* AlgNumbers) (ApproximableFamily : SaturatedFiltration Ω) (y : Ω) :
    value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.Δ) ≠ 0 := by
  intro h
  have hinj : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp : M.Δ.map (ι.comp (algebraMap (𝓞 K) K)) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 M.ne_zero
  apply hp
  apply transcendental_iff.1 ApproximableFamily.transcendental
  simpa [value2, aeval_def, eval₂_map, RingHom.comp_assoc] using h
theorem differential_step_eq_model_step_quotient (M : ImportedModel K δ Λ) (ι : K →+* AlgNumbers) (ApproximableFamily : SaturatedFiltration Ω) (y : Ω) (hM : M.ForGenericSequence ι ApproximableFamily y)
    (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (e : Ω) * value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.R) *
        ApproximableFamily.d (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y A / value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.Δ) ^ (k + 1)) +
      (c : Ω) * ApproximableFamily.d (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.R)) *
        (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y A / value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.Δ) ^ (k + 1)) =
      value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (filterNumeratorStep M e c k A) /
        value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.Δ) ^ (k + 2) := by
  classical
  set ev := value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y with hRealization
  have hD := value_C_delta_ne_zero M ι ApproximableFamily y
  rw [← hRealization] at hD
  have hg : ev M.g = 0 := hM.1
  have h0 : ev (coefficientDerivative M.g) + ev (derivative M.g) * ApproximableFamily.d y = 0 := by
    rw [hRealization, ← derivation_value_chain_rule, hM.1, map_zero]
  obtain ⟨Q, hQ⟩ := M.dvdDerivativeSub
  have hB : ev M.B * ev (derivative M.g) = ev (.C M.Δ) := by
    have := congrArg ev hQ
    simp only [hRealization, value2, eval₂_sub, eval₂_mul] at this hg ⊢
    rw [hg, zero_mul, sub_eq_zero] at this
    exact this
  have hdy : ev (.C M.Δ) * ApproximableFamily.d y = - (ev M.B * ev (coefficientDerivative M.g)) := by
    linear_combination ev M.B * h0 - ApproximableFamily.d y * hB
  have hC : ∀ p : (𝓞 K)[X], ApproximableFamily.d (ev (.C p)) = ev (.C (derivative p)) := by
    intro p
    rw [hRealization, derivation_value_chain_rule, derivative_C, coefficientDerivative]
    simp [value2, sum_C_index]
  have hE : ∀ P, ev P = eval₂RingHom (eval₂RingHom (((algebraMap AlgNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) ApproximableFamily.t) y P :=
    fun _ => rfl
  have hDYEq : ApproximableFamily.d y = -(ev M.B * ev (coefficientDerivative M.g)) / ev (.C M.Δ) := by
    field_simp
    linear_combination hdy
  have hEvalChainRule : ApproximableFamily.d (ev A) = ev (coefficientDerivative A) + ev (derivative A) * ApproximableFamily.d y := derivation_value_chain_rule ι ApproximableFamily y A
  rw [hE (filterNumeratorStep M e c k A)]
  simp only [filterNumeratorStep, map_mul, map_sub, map_add, map_natCast]
  simp only [← hE]
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, hC, hC, hEvalChainRule, hDYEq]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

end ArithmeticCore.PlaneModel2
