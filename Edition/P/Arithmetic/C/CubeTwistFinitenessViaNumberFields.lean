/- Reading edition
Combines point finiteness and auxiliary hypotheses to establish the cube twist reduction,
adjoining cube roots of rational constants in number fields.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace CubeTwistFinitenessReduction

theorem aeval_aeval_rat_cast_eq_cast_ev {F : Type} [Field F] [CharZero F] (g : BivariateRatPolynomial) (z : ℚ × ℚ) :
    aevalAeval (z.1 : F) (z.2 : F) g = (ev g z : F) := by
  have h : aevalAeval (R := ℚ) (z.1 : F) (z.2 : F) =
      (Algebra.ofId ℚ F).comp (aevalAeval (R := ℚ) z.1 z.2) := by
    apply (aevalAevalEquiv ℚ F).symm.injective
    simp
  rw [h, AlgHom.comp_apply, coe_aevalAeval_eq_evalEval, Algebra.ofId_apply, eq_ratCast]
  rfl

theorem exists_number_field_cube_root (c : ℚ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (γ : F), γ ^ 3 = (c : F) := by
  let F := (X ^ 3 - C c : ℚ[X]).SplittingField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have hdeg : (X ^ 3 - C c : ℚ[X]).degree = 3 := by
    rw [degree_X_pow_sub_C (by norm_num)]; rfl
  have homogeneous_eq_span_variable_pow := SplittingField.splits (X ^ 3 - C c : ℚ[X])
  obtain ⟨γ, hγ⟩ := homogeneous_eq_span_variable_pow.exists_eval_eq_zero (by rw [degree_map, hdeg]; norm_num)
  refine ⟨F, inferInstance, ⟨⟩, γ, ?_⟩
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X,
    eval_C, sub_eq_zero] at hγ
  rw [hγ, eq_ratCast]

theorem aeval_aeval_sub_rat {A : Type} [Field A] [CharZero A] (x y : A) (f : BivariateRatPolynomial) (a : ℚ) :
    aevalAeval x y (f - C (C a)) = aevalAeval x y f - a := by
  rw [map_sub, aevalAeval_C, aeval_C, eq_ratCast]

end CubeTwistFinitenessReduction

open CubeTwistFinitenessReduction in
theorem cube_twist_finiteness_reduction : CubeTwistFinitenessReduction := by
  intro hL hT hC hI f a b hm hd hab hga hgb
  obtain ⟨hsa, A₁, A₂, hA₁, hA₂, Ω, _, _, x, ρ, hfx, hStepError⟩ := hga
  obtain ⟨hsb, B, B', hB, -, Ω', _, _, x', ρ', -, hGeneric⟩ := hgb
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact hGeneric (by rw [map_zero, div_zero]; exact isAlgebraic_zero)
  have hG : ∀ e : ℚ, f - C (C e) ≠ 0 := by
    intro e h
    rw [sub_eq_zero] at h
    rw [h, natDegree_C] at hd
    omega
  have hAevalSubNeZero : aevalAeval x ρ (f - C (C b)) ≠ 0 := by
    rw [aeval_aeval_sub_rat, hfx, sub_ne_zero]
    exact_mod_cast hab
  obtain ⟨K, _, _, P, s, htop, hfin, hs, huniv⟩ := hC f a b hm hd hab hsa
  have hind := hI K Ω P x ρ (B * (f - C (C a))) (A₂ * (f - C (C b))) (A₁ * (f - C (C b)))
    (mul_ne_zero hB0 (hG a)) (by rw [map_mul, aeval_aeval_sub_rat, hfx, sub_self, mul_zero])
    (by rwa [map_mul, map_mul, mul_div_mul_right _ _ hAevalSubNeZero])
  have hU := hind.ne_zero 0
  have hW : P.evalPolynomial (A₁ * (f - C (C b))) ≠ 0 := fun h => hU (by simp [h])
  simp only [Matrix.cons_val_zero] at hU
  simp only [TwoVariableDifferentialCoordinates.evalPolynomial, map_mul, aeval_aeval_sub_rat] at hU hW hind
  have hBK := left_ne_zero_of_mul (div_ne_zero_iff.mp hU).1
  have haK := right_ne_zero_of_mul (div_ne_zero_iff.mp hU).1
  have hAK := left_ne_zero_of_mul hW
  have hKAux := right_ne_zero_of_mul hW
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply haK
    rw [TwoVariableDifferentialCoordinates.evalPolynomial] at hs
    rw [← hs]
    ring
  have hs' : s⁻¹ ^ 3 * (P.evalPolynomial f - a) = P.evalPolynomial f - b := by
    rw [← hs]
    field_simp
  let φ : Fin 3 → K := ![P.evalPolynomial (A₁ * A₁ * B) / ((P.evalPolynomial f - a) ^ 2 * (P.evalPolynomial f - b)),
    P.evalPolynomial (B * B * A₁) / ((P.evalPolynomial f - b) ^ 2 * (P.evalPolynomial f - a)),
    P.evalPolynomial (A₁ * A₂ * B) / ((P.evalPolynomial f - a) ^ 2 * (P.evalPolynomial f - b))]
  have hDivBound : ![φ 1 / φ 0, φ 2 / φ 0] = ![aevalAeval P.x P.y B * (aevalAeval P.x P.y f - a) /
      (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)), aevalAeval P.x P.y A₂ *
      (aevalAeval P.x P.y f - b) / (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b))] := by
    have h1 : φ 1 / φ 0 = aevalAeval P.x P.y B * (aevalAeval P.x P.y f - a) /
        (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)) := by
      change P.evalPolynomial (B * B * A₁) / ((P.evalPolynomial f - b) ^ 2 * (P.evalPolynomial f - a)) /
        (P.evalPolynomial (A₁ * A₁ * B) / ((P.evalPolynomial f - a) ^ 2 * (P.evalPolynomial f - b))) = _
      simp only [TwoVariableDifferentialCoordinates.evalPolynomial, map_mul]
      field_simp
    have h2 : φ 2 / φ 0 = aevalAeval P.x P.y A₂ * (aevalAeval P.x P.y f - b) /
        (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)) := by
      change P.evalPolynomial (A₁ * A₂ * B) / ((P.evalPolynomial f - a) ^ 2 * (P.evalPolynomial f - b)) /
        (P.evalPolynomial (A₁ * A₁ * B) / ((P.evalPolynomial f - a) ^ 2 * (P.evalPolynomial f - b))) = _
      simp only [TwoVariableDifferentialCoordinates.evalPolynomial, map_mul]
      field_simp
    ext i
    fin_cases i
    exacts [h1, h2]
  have hreg : ∀ i O, IsNontrivialWithTranscendentalResidue O → P.RegularAt2 O 3 (φ i) := by
    intro i O hO
    fin_cases i
    · exact hT K P s f A₁ A₁ B a b hfin hm hab hs hsa hsb hA₁ hA₁ hB O hO
    · exact hT K P s⁻¹ f B B A₁ b a hfin hm hab.symm hs' hsb hsa hB hB hA₁ O hO
    · exact hT K P s f A₁ A₂ B a b hfin hm hab hs hsa hsb hA₁ hA₂ hB O hO
  obtain ⟨H, hHNonneg, hfinite⟩ := hL K P s 3 φ htop (hDivBound ▸ hind) hreg
  refine ⟨H, hHNonneg, fun c hc => ?_⟩
  classical
  obtain ⟨F, _, _, γ, hγ⟩ := exists_number_field_cube_root c
  let t : ℚ × ℚ → ℚ := fun z =>
    if h : ∃ t : ℚ, c * t ^ 3 * (ev f z - b) = ev f z - a then h.choose else 0
  let g : ℚ × ℚ → Fin 3 → F := fun z => ![(z.1 : F), (z.2 : F), γ * (t z : F)]
  have hinj : Function.Injective g := by
    intro z w h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_inj] at h0 h1
    exact Prod.ext h0 h1
  refine Set.Finite.of_finite_image ((hfinite F).subset ?_) hinj.injOn
  rintro _ ⟨z, ⟨hEstimate11, ht⟩, rfl⟩
  have hg0 : aevalAeval (R := ℚ) (g z 0) (g z 1) = aevalAeval (z.1 : F) (z.2 : F) := rfl
  refine ⟨fun R hR => huniv F (g z) ?_ R hR, ?_⟩
  · have hStable : c * t z ^ 3 * (ev f z - b) = ev f z - a := by
      simp only [t]
      split_ifs
      exact ht.choose_spec
    have h2 : g z 2 = γ * (t z : F) := rfl
    rw [hg0, h2, aeval_aeval_rat_cast_eq_cast_ev, mul_pow, hγ]
    exact_mod_cast hStable
  · rw [hg0, aeval_aeval_rat_cast_eq_cast_ev]
    exact_mod_cast hEstimate11

end ArithmeticCore.Deduction2.RationalValues2
