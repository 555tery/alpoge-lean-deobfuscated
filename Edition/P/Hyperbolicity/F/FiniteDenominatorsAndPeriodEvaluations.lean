/- Reading edition
Clears denominators for finite families, relates subalgebra evaluations to period points,
and proves a perturbation bound for nonvanishing complex linear combinations.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds
import P.Hyperbolicity.P.PeriodPointPolynomialSpecialization

noncomputable section

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2.PeriodValuationObstruction

open ArithmeticCore.Hyperbolic2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem exists_common_denominator31 (A : Subalgebra k K) (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x * b = a)
    {E : Type} [Finite E] (x : E → K) : ∃ h ∈ A, h ≠ 0 ∧ ∀ e, h * x e ∈ A := by
  classical
  have := Fintype.ofFinite E
  choose a ha b hb hNonneg6 hab using hA
  refine ⟨∏ e, b (x e), Subalgebra.prod_mem _ fun e _ => hb _,
    Finset.prod_ne_zero_iff.2 fun e _ => hNonneg6 _,
    fun e => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), mul_comm (b (x e)), mul_assoc,
    mul_comm _ (x e), hab]
  exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun e _ => hb _) (ha _)

def subalgebraEval (R : Subalgebra k K) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R) :
    Polynomial (MvPolynomial (Fin n) k) →+* R :=
  Polynomial.eval₂RingHom (aeval fun i => (⟨ξ i, hξ i⟩ : R) :
    MvPolynomial (Fin n) k →ₐ[k] R).toRingHom ⟨t, ht⟩

theorem coe_subalgebraEval_eq_fractionValue (R : Subalgebra k K) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : (subalgebraEval R hξ ht S : K) = evalPolynomialAtParams ξ t S := by
  have : R.val.toRingHom.comp (subalgebraEval R hξ ht) = evalParamsVarsHom ξ t := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [subalgebraEval, evalParamsVarsHom, RingHom.comp_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact MvPolynomial.comp_aeval_apply (fun i => (⟨ξ i, hξ i⟩ : R)) R.val a
    · simp [subalgebraEval, evalParamsVarsHom]
  rw [← residue_hom_eq_fraction_value, ← this]
  rfl

theorem aeval_ne_zero2 [Algebra k ℂ] {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n}
    (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) {h : MvPolynomial (Fin n) k} (hh : h ≠ 0) : aeval ξ h ≠ 0 := by
  obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := hDataZ
  intro h0
  have hDivEq2 : P ∣ Polynomial.C h := (hdvd _).1 (by rw [fraction_value_C, h0])
  have hdeg : 0 < P.natDegree := by
    have := Z.degree_pos
    rw [hP, complexifyPolynomial] at this
    exact this.trans_le (Polynomial.natDegree_map_le)
  have := Polynomial.natDegree_le_of_dvd hDivEq2 (Polynomial.C_ne_zero.2 hh)
  rw [Polynomial.natDegree_C] at this
  omega

theorem exists_period_point_of_alg_hom [Algebra k ℂ] {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n}
    (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (R : Subalgebra k K) (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (hΔ : (aeval ξ Δ)⁻¹ ∈ R)
    (w : R →ₐ[k] ℂ) : ∃ p ∈ Z.periodPoints2, ∀ S, evalAtPointHom p S = w (subalgebraEval R hξ ht S) := by
  set p : ComplexVec n × ℂ := (fun i => w ⟨ξ i, hξ i⟩, w ⟨t, ht⟩)
  have hpS : ∀ S, evalAtPointHom p S = w (subalgebraEval R hξ ht S) := by
    intro S
    have : (evalAtPointHom p : Polynomial (MvPolynomial (Fin n) k) →+* ℂ) =
        w.toRingHom.comp (subalgebraEval R hξ ht) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [evalAtPointHom, subalgebraEval, p, RingHom.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact (MvPolynomial.comp_aeval_apply (fun i => (⟨ξ i, hξ i⟩ : R)) w a).symm
      · simp [evalAtPointHom, subalgebraEval, p]
    rw [this]
    rfl
  have hDiscNeZero : aeval ξ Δ ≠ 0 := aeval_ne_zero2 hDataZ (fun h0 => Z.hDisc7 (by rw [hDataZ.1, h0, map_zero]))
  refine ⟨p, ⟨?_, ?_⟩, hpS⟩
  · obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := hDataZ
    rw [hP, ← point_eval_eq_eval_complexification, hpS]
    have : subalgebraEval R hξ ht P = 0 := Subtype.ext (by rw [coe_subalgebraEval_eq_fractionValue]; exact (hdvd P).2 dvd_rfl)
    rw [this, map_zero]
  · rw [← hDataZ.point_eval_C_delta, hpS]
    intro h0
    have h1 : subalgebraEval R hξ ht (Polynomial.C Δ) * ⟨(aeval ξ Δ)⁻¹, hΔ⟩ = 1 :=
      Subtype.ext (by simp [coe_subalgebraEval_eq_fractionValue, fraction_value_C, mul_inv_cancel₀ hDiscNeZero])
    have := congrArg w h1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this

theorem exists_fraction_of_coords_or_inv [Algebra k ℂ] {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n}
    (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (A : Subalgebra k K) (hξ : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A)
    (ht : t ∈ A ∨ t⁻¹ ∈ A) :
    ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x * b = a := by
  set E := IntermediateField.adjoin k (A : Set K)
  have hmem : ∀ y : K, y ∈ A ∨ y⁻¹ ∈ A → y ∈ E := by
    rintro y (hy | hy)
    · exact IntermediateField.subset_adjoin _ _ hy
    · simpa using E.inv_mem (IntermediateField.subset_adjoin _ _ hy)
  have hXiMem3 : ∀ i, ξ i ∈ E.toSubalgebra := fun i => hmem _ (hξ i)
  have hTMem : t ∈ E.toSubalgebra := hmem _ ht
  intro x
  have hxE : x ∈ E := by
    obtain ⟨S, h, hh, hx⟩ := hDataZ.2.2 x
    have h0 := aeval_ne_zero2 hDataZ hh
    have hx' : x = evalPolynomialAtParams ξ t S / aeval ξ h := by rw [← hx, mul_div_cancel_right₀ _ h0]
    rw [hx']
    refine E.div_mem ?_ ?_
    · have := (subalgebraEval E.toSubalgebra hXiMem3 hTMem S).2
      rwa [coe_subalgebraEval_eq_fractionValue] at this
    · have := (subalgebraEval E.toSubalgebra hXiMem3 hTMem (Polynomial.C h)).2
      rwa [coe_subalgebraEval_eq_fractionValue, fraction_value_C] at this
  rw [IntermediateField.mem_adjoin_iff_div] at hxE
  obtain ⟨r, hr, s, hs, rfl⟩ := hxE
  rw [Algebra.adjoin_eq] at hr hs
  by_cases hs0 : s = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [hs0]⟩
  · exact ⟨r, hr, s, hs, hs0, div_mul_cancel₀ r hs0⟩

theorem exists_pos_mul_norm_sq_lt_linear_form_sq {ι κ : Type} [Fintype ι] [Fintype κ] (c y : ι → ℂ) (B : ℝ)
    (hy : ∑ a, c a * y a ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ (x : ι → ℂ) (x' : κ → ℂ), (∀ a, ‖x a - y a‖ < ε) → (∀ j, ‖x' j‖ < ε) →
      B * normSq2 x' < ‖∑ a, c a * x a‖ ^ 2 := by
  set D := ‖∑ a, c a * y a‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 hy
  set C := ∑ a, ‖c a‖ with hC
  have hCNonneg : 0 ≤ C := Finset.sum_nonneg fun a _ => norm_nonneg _
  set M := |B| * (Fintype.card κ : ℝ) with hM
  have hMBound : 0 ≤ M := by positivity
  set ε := min 1 (min (D / (2 * (C + 1))) (D ^ 2 / (8 * (M + 1)))) with hε
  have hε0 : 0 < ε := by positivity
  have hLeOne : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ D / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hEpsilonThird : ε ≤ D ^ 2 / (8 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, fun x x' hx hx' => ?_⟩
  have h1 : ‖∑ a, c a * x a - ∑ a, c a * y a‖ ≤ C * ε := by
    rw [← Finset.sum_sub_distrib, hC, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hx a).le (norm_nonneg _)
  have hCe : C * ε ≤ D / 2 := by
    have : (C + 1) * ε ≤ D / 2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (C + 1))] at hε2
      nlinarith
    nlinarith
  have h2 : D / 2 ≤ ‖∑ a, c a * x a‖ := by
    have := norm_sub_norm_le (∑ a, c a * y a) (∑ a, c a * x a)
    rw [norm_sub_rev] at this
    linarith
  have h3 : normSq2 x' ≤ Fintype.card κ * ε ^ 2 := by
    unfold normSq2
    calc ∑ j, ‖x' j‖ ^ 2 ≤ ∑ _j : κ, ε ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hx' j).le 2
      _ = Fintype.card κ * ε ^ 2 := by simp
  have hnNonneg : 0 ≤ normSq2 x' := Finset.sum_nonneg fun j _ => by positivity
  have h4 : B * normSq2 x' ≤ M * ε ^ 2 := by
    calc B * normSq2 x' ≤ |B| * normSq2 x' := mul_le_mul_of_nonneg_right (le_abs_self B) hnNonneg
      _ ≤ |B| * (Fintype.card κ * ε ^ 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg B)
      _ = M * ε ^ 2 := by ring
  have h5 : M * ε ^ 2 ≤ D ^ 2 / 8 := by
    have : (M + 1) * ε ≤ D ^ 2 / 8 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 8 * (M + 1))] at hEpsilonThird
      nlinarith
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith
  have h6 : (D / 2) ^ 2 ≤ ‖∑ a, c a * x a‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

end ArithmeticCore.Hyperbolic2.PeriodValuationObstruction
