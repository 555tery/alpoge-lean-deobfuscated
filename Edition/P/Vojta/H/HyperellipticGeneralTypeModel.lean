/- Reading edition
Constructs a model of the function field of y² = x⁵ + 1 over ℚ and verifies general type
using the locally regular forms dx/y and x dx/y.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open Polynomial

private noncomputable def hyperellipticPolynomial : (RatFunc ℚ)[X] := X ^ 2 - C (RatFunc.X ^ 5 + 1)

private lemma hyperelliptic_polynomial_nat_degree : hyperellipticPolynomial.natDegree = 2 := by
  unfold hyperellipticPolynomial; compute_degree!

private lemma hyperelliptic_polynomial_monic : hyperellipticPolynomial.Monic := by
  unfold hyperellipticPolynomial; monicity!

private lemma sq_ne_X_pow_five_add_one (r : RatFunc ℚ) : r ^ 2 ≠ RatFunc.X ^ 5 + 1 := by
  intro h
  have h5 : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 5 + 1) := by
    simp [RatFunc.algebraMap_X]
  have hd : (RatFunc.X ^ 5 + 1 : RatFunc ℚ).intDegree = 5 := by
    rw [h5, RatFunc.intDegree_polynomial]
    norm_num [natDegree_X_pow_add_C]
  have hNonzero : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) ≠ 0 := by
    intro h0; rw [h0] at hd; simp at hd
  have hr : r ≠ 0 := by rintro rfl; exact hNonzero (by simpa using h.symm)
  rw [← h, pow_two, RatFunc.intDegree_mul hr hr] at hd
  omega

private lemma hyperelliptic_polynomial_irreducible : Irreducible hyperellipticPolynomial := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hyperelliptic_polynomial_nat_degree])
    (by rw [hyperelliptic_polynomial_nat_degree]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [mem_roots hyperelliptic_polynomial_monic.ne_zero, IsRoot, hyperellipticPolynomial] at hr
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hr
  exact sq_ne_X_pow_five_add_one r (sub_eq_zero.mp hr)

private theorem fact_hyperelliptic_irreducible : Fact (Irreducible hyperellipticPolynomial) :=
  ⟨hyperelliptic_polynomial_irreducible⟩

attribute [local instance] fact_hyperelliptic_irreducible

private abbrev HyperellipticField : Type := AdjoinRoot hyperellipticPolynomial

private theorem hyperelliptic_field_char_zero : CharZero HyperellipticField :=
  charZero_of_injective_algebraMap (algebraMap ℚ HyperellipticField).injective

attribute [local instance] hyperelliptic_field_char_zero

private noncomputable def curveX : HyperellipticField := algebraMap (RatFunc ℚ) HyperellipticField RatFunc.X

private noncomputable def hyperellipticRoot : HyperellipticField := AdjoinRoot.root hyperellipticPolynomial

private lemma curve_y_sq_eq_curve_x_pow_five_add_one : hyperellipticRoot ^ 2 = curveX ^ 5 + 1 := by
  have h : AdjoinRoot.mk hyperellipticPolynomial (X ^ 2 - C (RatFunc.X ^ 5 + 1)) = 0 := AdjoinRoot.mk_self
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_add, map_one] at h
  rw [hyperellipticRoot, curveX, AdjoinRoot.algebraMap_eq]
  linear_combination h

private theorem rat_func_algebraic_over_polynomial : Algebra.IsAlgebraic ℚ[X] (RatFunc ℚ) :=
  IsLocalization.isAlgebraic (RatFunc ℚ) (nonZeroDivisors ℚ[X])

attribute [local instance] rat_func_algebraic_over_polynomial

private theorem curve_field_finite_over_rat_func : Module.Finite (RatFunc ℚ) HyperellipticField :=
  (AdjoinRoot.powerBasis hyperelliptic_polynomial_irreducible.ne_zero).finite

attribute [local instance] curve_field_finite_over_rat_func

private theorem curve_field_algebraic_over_polynomial : Algebra.IsAlgebraic ℚ[X] HyperellipticField :=
  Algebra.IsAlgebraic.trans ℚ[X] (RatFunc ℚ) HyperellipticField

attribute [local instance] curve_field_algebraic_over_polynomial

private theorem curve_field_faithful_polynomial_smul : FaithfulSMul ℚ[X] HyperellipticField := by
  rw [faithfulSMul_iff_algebraMap_injective,
    IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) HyperellipticField]
  exact (algebraMap (RatFunc ℚ) HyperellipticField).injective.comp
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ))

attribute [local instance] curve_field_faithful_polynomial_smul

private lemma curve_x_eq_algebra_map_X : curveX = algebraMap ℚ[X] HyperellipticField X := by
  rw [curveX, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) HyperellipticField, RatFunc.algebraMap_X]

private lemma curve_x_transcendence_basis : IsTranscendenceBasis ℚ fun _ : Fin 1 => curveX := by
  have h := (IsTranscendenceBasis.polynomial (Fin 1) ℚ).algebraMap_comp (A := HyperellipticField)
  convert h using 1
  funext i
  simp [curve_x_eq_algebra_map_X]

private lemma curve_x_transcendental : Transcendental ℚ curveX :=
  (algebraicIndependent_unique_type_iff.mp curve_x_transcendence_basis.1 :)

private theorem curve_field_formally_etale : Algebra.FormallyEtale ℚ[X] HyperellipticField :=
  have : Algebra.FormallyEtale ℚ[X] (RatFunc ℚ) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℚ[X])
  have : Algebra.FormallyEtale (RatFunc ℚ) HyperellipticField :=
    Algebra.FormallyEtale.of_isSeparable _ _
  Algebra.FormallyEtale.comp ℚ[X] (RatFunc ℚ) HyperellipticField

attribute [local instance] curve_field_formally_etale

private noncomputable def derivWithRespectTo : Ω[HyperellipticField⁄ℚ] →ₗ[HyperellipticField] HyperellipticField :=
  LinearMap.liftBaseChange HyperellipticField
      ((Algebra.linearMap ℚ[X] HyperellipticField) ∘ₗ
        (Polynomial.derivative' (R := ℚ)).liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ ℚ[X] HyperellipticField).symm.toLinearMap

private lemma differential_x_functional_dx : derivWithRespectTo (KaehlerDifferential.D ℚ HyperellipticField curveX) = 1 := by
  rw [derivWithRespectTo, LinearMap.comp_apply, LinearEquiv.coe_coe, curve_x_eq_algebra_map_X,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  simp


private noncomputable abbrev hyperellipticDifferential (z : HyperellipticField) : Ω[HyperellipticField⁄ℚ] :=
  KaehlerDifferential.D ℚ HyperellipticField z

private noncomputable def tensorDifferential (z : HyperellipticField) : PluriForm2 ℚ HyperellipticField 1 1 :=
  PiTensorProduct.tprod HyperellipticField fun _ => wedgeD2 ℚ 1 fun _ => z

private lemma multilinear_fin_one_smul {M N : Type} [AddCommGroup M] [Module HyperellipticField M]
    [AddCommGroup N] [Module HyperellipticField N] (f : MultilinearMap HyperellipticField (fun _ : Fin 1 => M) N)
    (a : HyperellipticField) (v : M) : f (fun _ => a • v) = a • f fun _ => v := by
  simpa using f.map_smul_univ (fun _ => a) fun _ => v

private lemma tensor_differential_smul_congr {a b z₁ z₂ : HyperellipticField} (h : a • hyperellipticDifferential z₁ = b • hyperellipticDifferential z₂) :
    a • tensorDifferential z₁ = b • tensorDifferential z₂ := by
  have key : ∀ (c : HyperellipticField) (z : HyperellipticField), c • tensorDifferential z =
      PiTensorProduct.tprod HyperellipticField fun _ : Fin 1 =>
        exteriorPower.ιMulti HyperellipticField 1 fun _ : Fin 1 => c • hyperellipticDifferential z := by
    intro c z
    have e1 := multilinear_fin_one_smul
      (exteriorPower.ιMulti HyperellipticField 1 (M := Ω[HyperellipticField⁄ℚ])).toMultilinearMap c (hyperellipticDifferential z)
    rw [AlternatingMap.coe_multilinearMap] at e1
    rw [e1, multilinear_fin_one_smul (PiTensorProduct.tprod HyperellipticField)]
    rfl
  rw [key, key, h]

private noncomputable def tensorXFunctional : PluriForm2 ℚ HyperellipticField 1 1 →ₗ[HyperellipticField] HyperellipticField :=
  derivWithRespectTo ∘ₗ exteriorPower.alternatingMapLinearEquiv
      (AlternatingMap.ofSubsingleton HyperellipticField Ω[HyperellipticField⁄ℚ] Ω[HyperellipticField⁄ℚ] (0 : Fin 1)
        LinearMap.id) ∘ₗ
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap

private lemma tensor_x_functional_apply (z : HyperellipticField) : tensorXFunctional (tensorDifferential z) = derivWithRespectTo (hyperellipticDifferential z) := by
  simp [tensorXFunctional, tensorDifferential, wedgeD2, PiTensorProduct.subsingletonEquiv_apply_tprod,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private lemma aeval_curve_x_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : aeval curveX p ≠ 0 :=
  fun h => curve_x_transcendental ⟨p, hp, h⟩

private lemma curve_x_ne_zero : curveX ≠ 0 := by
  simpa using aeval_curve_x_ne_zero (X_ne_zero (R := ℚ))

private lemma curve_y_ne_zero : hyperellipticRoot ≠ 0 := by
  intro h
  have h' := curve_y_sq_eq_curve_x_pow_five_add_one
  rw [h] at h'
  exact aeval_curve_x_ne_zero (X_pow_add_C_ne_zero (by norm_num : 0 < 5) (1 : ℚ))
    (by simp; linear_combination -h')

private lemma curve_y_sq_sub_five_ne_zero : hyperellipticRoot ^ 2 - 5 ≠ 0 := by
  intro h
  exact aeval_curve_x_ne_zero (X_pow_sub_C_ne_zero (by norm_num : 0 < 5) (4 : ℚ))
    (by simp; linear_combination h - curve_y_sq_eq_curve_x_pow_five_add_one)

private lemma curve_differential_relation2 : (2 * hyperellipticRoot) • hyperellipticDifferential hyperellipticRoot = (5 * curveX ^ 4) • hyperellipticDifferential curveX := by
  have h := congrArg (KaehlerDifferential.D ℚ HyperellipticField) curve_y_sq_eq_curve_x_pow_five_add_one
  simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, add_zero] at h
  simpa [mul_smul, ← Nat.cast_smul_eq_nsmul HyperellipticField] using h

private lemma dy_eq_smul_dx : hyperellipticDifferential hyperellipticRoot = (5 * curveX ^ 4 / (2 * hyperellipticRoot)) • hyperellipticDifferential curveX := by
  have h2 : (2 * hyperellipticRoot) ≠ 0 := mul_ne_zero two_ne_zero curve_y_ne_zero
  calc hyperellipticDifferential hyperellipticRoot = (2 * hyperellipticRoot)⁻¹ • ((2 * hyperellipticRoot) • hyperellipticDifferential hyperellipticRoot) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = _ := by rw [curve_differential_relation2, smul_smul, div_eq_mul_inv,                             mul_comm]

private noncomputable def infinityParameter : HyperellipticField := curveX ^ 2 * hyperellipticRoot⁻¹

private lemma d_infinity_parameter_eq_smul_dx : hyperellipticDifferential infinityParameter = (curveX * (4 - curveX ^ 5) / (2 * hyperellipticRoot ^ 3)) • hyperellipticDifferential curveX := by
  have hScaledY : infinityParameter * hyperellipticRoot = curveX ^ 2 := by rw [infinityParameter, mul_assoc, inv_mul_cancel₀ curve_y_ne_zero, mul_one]
  have h := congrArg (KaehlerDifferential.D ℚ HyperellipticField) hScaledY
  rw [Derivation.leibniz, Derivation.leibniz_pow] at h
  calc hyperellipticDifferential infinityParameter = hyperellipticRoot⁻¹ • (hyperellipticRoot • hyperellipticDifferential infinityParameter) := by rw [smul_smul, inv_mul_cancel₀ curve_y_ne_zero, one_smul]
    _ = hyperellipticRoot⁻¹ • ((2 * curveX) • hyperellipticDifferential curveX - infinityParameter • hyperellipticDifferential hyperellipticRoot) := by
        congr 1
        rw [eq_sub_iff_add_eq, add_comm, h]
        norm_num [mul_smul, ← Nat.cast_smul_eq_nsmul                    HyperellipticField]
    _ = _ := by
        rw [dy_eq_smul_dx, smul_smul, ← sub_smul, smul_smul]
        congr 1
        rw [infinityParameter]
        field_simp [curve_y_ne_zero]
        linear_combination (4 * curveX) * curve_y_sq_eq_curve_x_pow_five_add_one

private noncomputable def curveForms : Fin 2 → PluriForm2 ℚ HyperellipticField 1 1 :=
  ![hyperellipticRoot⁻¹ • tensorDifferential curveX, (curveX * hyperellipticRoot⁻¹) • tensorDifferential curveX]

private lemma regular_over_of_smul_differential {S : Set HyperellipticField} {ω : PluriForm2 ℚ HyperellipticField 1 1}
    (c z : HyperellipticField) (hc : c ∈ S) (hz : z ∈ S) (h : ω = c • tensorDifferential z) :
    IsRegularOn2 ℚ 1 1 S ω :=
  ⟨1, fun _ => c, fun _ _ _ => z, fun _ => hc, fun _ _ _ => hz, by rw [h, Fin.sum_univ_one]; rfl⟩

private lemma forms_regular_of_x_and_inv_y (S : Subalgebra ℚ HyperellipticField) (hx : curveX ∈ S) (hWitness : hyperellipticRoot⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn2 ℚ 1 1 (S : Set HyperellipticField) (curveForms i) := by
  fin_cases i
  · exact regular_over_of_smul_differential _ _ hWitness hx rfl
  · exact regular_over_of_smul_differential _ _ (S.mul_mem hx hWitness) hx rfl

private lemma forms_regular_of_y_and_inv_x (S : Subalgebra ℚ HyperellipticField) (hy : hyperellipticRoot ∈ S) (hu : curveX⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn2 ℚ 1 1 (S : Set HyperellipticField) (curveForms i) := by
  fin_cases i
  · refine regular_over_of_smul_differential ((2 / 5 : ℚ) • curveX⁻¹ ^ 4) hyperellipticRoot (S.smul_mem (pow_mem hu 4) _) hy ?_
    apply tensor_differential_smul_congr
    rw [dy_eq_smul_dx, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [curve_x_ne_zero, curve_y_ne_zero]
  · refine regular_over_of_smul_differential ((2 / 5 : ℚ) • curveX⁻¹ ^ 3) hyperellipticRoot (S.smul_mem (pow_mem hu 3) _) hy ?_
    apply tensor_differential_smul_congr
    rw [dy_eq_smul_dx, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [curve_x_ne_zero, curve_y_ne_zero]

private lemma one_sub_inv_y_sq_eq_div : (1 + -hyperellipticRoot⁻¹ * hyperellipticRoot⁻¹ : HyperellipticField) = (hyperellipticRoot ^ 2 - 1) / hyperellipticRoot ^ 2 := by
  field_simp [curve_y_ne_zero]
  ring

private lemma one_sub_five_inv_y_sq_eq_div :
    (1 + ((-5 : ℚ) • hyperellipticRoot⁻¹) * hyperellipticRoot⁻¹ : HyperellipticField) = (hyperellipticRoot ^ 2 - 5) / hyperellipticRoot ^ 2 := by
  rw [Algebra.smul_def]
  simp only [map_neg, map_ofNat]
  field_simp [curve_y_ne_zero]
  ring

private lemma curve_y_sq_sub_one_ne_zero : hyperellipticRoot ^ 2 - 1 ≠ 0 := by
  rw [curve_y_sq_eq_curve_x_pow_five_add_one, add_sub_cancel_right]
  exact pow_ne_zero _ curve_x_ne_zero

private lemma forms_regular_at_infinity (S : Subalgebra ℚ HyperellipticField) (ht : infinityParameter ∈ S)
    (ha : (1 + -hyperellipticRoot⁻¹ * hyperellipticRoot⁻¹)⁻¹ ∈ S) (hb : (1 + ((-5 : ℚ) • hyperellipticRoot⁻¹) * hyperellipticRoot⁻¹)⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn2 ℚ 1 1 (S : Set HyperellipticField) (curveForms i) := by
  fin_cases i
  · refine regular_over_of_smul_differential
      ((-2 : ℚ) • (infinityParameter ^ 2 * (1 + -hyperellipticRoot⁻¹ * hyperellipticRoot⁻¹)⁻¹ * (1 + ((-5 : ℚ) • hyperellipticRoot⁻¹) * hyperellipticRoot⁻¹)⁻¹)) infinityParameter
      (S.smul_mem (S.mul_mem (S.mul_mem (pow_mem ht 2) ha) hb) _) ht ?_
    apply tensor_differential_smul_congr
    rw [d_infinity_parameter_eq_smul_dx, smul_smul]
    congr 1
    rw [one_sub_inv_y_sq_eq_div, one_sub_five_inv_y_sq_eq_div, inv_div, inv_div, Algebra.smul_def, infinityParameter]
    simp only [map_neg, map_ofNat]
    field_simp [curve_x_ne_zero, curve_y_ne_zero, curve_y_sq_sub_one_ne_zero, curve_y_sq_sub_five_ne_zero]
    linear_combination (hyperellipticRoot ^ 2 + curveX ^ 5 - 5) * curve_y_sq_eq_curve_x_pow_five_add_one
  · refine regular_over_of_smul_differential ((-2 : ℚ) • (1 + ((-5 : ℚ) • hyperellipticRoot⁻¹) * hyperellipticRoot⁻¹)⁻¹) infinityParameter
      (S.smul_mem hb _) ht ?_
    apply tensor_differential_smul_congr
    rw [d_infinity_parameter_eq_smul_dx, smul_smul]
    congr 1
    rw [one_sub_five_inv_y_sq_eq_div, inv_div, Algebra.smul_def]
    simp only [map_neg, map_ofNat]
    field_simp [curve_x_ne_zero, curve_y_ne_zero, curve_y_sq_sub_five_ne_zero]
    linear_combination curve_y_sq_eq_curve_x_pow_five_add_one

private lemma forms_regular_of_local_x_y (S : Subalgebra ℚ HyperellipticField)
    (hloc : ∀ a ∈ S, a⁻¹ ∈ S ∨ ∀ c ∈ S, (1 + c * a)⁻¹ ∈ S) (hx : curveX ∈ S) (hy : hyperellipticRoot ∈ S)
    (i : Fin 2) : IsRegularOn2 ℚ 1 1 (S : Set HyperellipticField) (curveForms i) := by
  rcases hloc hyperellipticRoot hy with h | h
  · exact forms_regular_of_x_and_inv_y S hx h i
  · refine forms_regular_of_y_and_inv_x S hy ?_ i
    have e : curveX⁻¹ = -curveX ^ 4 * (1 + -hyperellipticRoot * hyperellipticRoot)⁻¹ := by
      rw [show (1 + -hyperellipticRoot * hyperellipticRoot) = -curveX ^ 5 by linear_combination -curve_y_sq_eq_curve_x_pow_five_add_one]
      field_simp [curve_x_ne_zero]
    rw [e]
    exact S.mul_mem (S.neg_mem (pow_mem hx 4)) (h _ (S.neg_mem hy))

section LocalRing

variable {K : Type} [Field K] [Algebra ℚ K] (Y : ImportedModel ℚ K)

private def chartLocalSubalgebra (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chart2 b)) :
    Subalgebra ℚ K where
  carrier := Y.localRing2 b q
  mul_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.chart2 b).mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.chart2 b).add_mem ((Y.chart2 b).mul_mem s₂.2 h₁) ((Y.chart2 b).mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' := by
    intro r
    refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
    simpa using (Y.chart2 b).algebraMap_mem r

private lemma mem_chart_local_of_mem_chart {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.chart2 b)} {z : K} (hz : z ∈ Y.chart2 b) : z ∈ chartLocalSubalgebra Y b q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hz⟩

private lemma coord_ratio_mem_chart_local (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chart2 b))
    (i : Fin (Y.M + 1)) :
    Y.x i / Y.x b ∈ chartLocalSubalgebra Y b q :=
  mem_chart_local_of_mem_chart Y (Algebra.subset_adjoin ⟨i, rfl⟩)

private lemma chart_local_inverse_dichotomy {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chart2 b)} {a : K}
    (ha : a ∈ chartLocalSubalgebra Y b q) : a⁻¹ ∈ chartLocalSubalgebra Y b q ∨
      ∀ c ∈ chartLocalSubalgebra Y b q, (1 + c * a)⁻¹ ∈ chartLocalSubalgebra Y b q := by
  obtain ⟨s, hs, hsa⟩ := ha
  by_cases hα : (⟨_, hsa⟩ : Y.chart2 b) ∈ q.asIdeal
  · right
    rintro c ⟨s', hs', hFourK⟩
    by_cases h0 : 1 + c * a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨s * s' + ⟨_, hFourK⟩ * ⟨_, hsa⟩, fun h => ?_, ?_⟩
    · have := q.asIdeal.sub_mem h (q.asIdeal.mul_mem_left ⟨_, hFourK⟩ hα)
      rw [add_sub_cancel_right] at this
      exact (q.isPrime.mem_or_mem this).elim hs hs'
    · show ((s : K) * s' + (s' * c) * (s * a)) * (1 + c * a)⁻¹ ∈ Y.chart2 b
      rw [show ((s : K) * s' + (s' * c) * (s * a)) = s * s' * (1 + c * a) by ring, mul_assoc,
        mul_inv_cancel₀ h0, mul_one]
      exact (Y.chart2 b).mul_mem s.2 s'.2
  · left
    by_cases h0 : a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨⟨_, hsa⟩, hα, ?_⟩
    show (s : K) * a * a⁻¹ ∈ Y.chart2 b
    rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
    exact s.2

end LocalRing

private lemma rat_func_mem_of_curve_x_mem (E : IntermediateField ℚ HyperellipticField) (hx : curveX ∈ E)
    (r : RatFunc ℚ) : algebraMap (RatFunc ℚ) HyperellipticField r ∈ E := by
  have hPolyBound4 : ∀ p : ℚ[X],
      algebraMap (RatFunc ℚ) HyperellipticField (algebraMap ℚ[X] (RatFunc ℚ) p) ∈ E := by
    intro p
    rw [← IsScalarTower.algebraMap_apply]
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ ℚ[X] HyperellipticField]
      exact E.algebraMap_mem a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a _ =>
      rw [map_mul, map_pow, ← curve_x_eq_algebra_map_X, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℚ ℚ[X] HyperellipticField]
      exact E.mul_mem (E.algebraMap_mem a) (pow_mem hx _)
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact E.div_mem (hPolyBound4 _) (hPolyBound4 _)

private lemma adjoin_curve_coordinates_eq_top :
    IntermediateField.adjoin ℚ (Set.range ![(1 : HyperellipticField), curveX, curveX ^ 2, hyperellipticRoot]) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range ![(1 : HyperellipticField), curveX, curveX ^ 2, hyperellipticRoot])
  have hx : curveX ∈ E := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hy : hyperellipticRoot ∈ E := IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩
  suffices h : ∀ z, z ∈ E from eq_top_iff.mpr fun z _ => h z
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      exact rat_func_mem_of_curve_x_mem E hx a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
      exact E.mul_mem h hy

private noncomputable def hyperellipticModel : ImportedModel ℚ HyperellipticField where
  M := 3
  x := ![1, curveX, curveX ^ 2, hyperellipticRoot]
  x_zero := rfl
  x_ne := by
    intro b
    fin_cases b <;> simp [curve_x_ne_zero, curve_y_ne_zero]
  auxProof := adjoin_curve_coordinates_eq_top

private lemma curve_forms_regular_on_model (i : Fin 2) (b : Fin (hyperellipticModel.M + 1))
    (q : PrimeSpectrum (hyperellipticModel.chart2 b)) :
    IsRegularOn2 ℚ 1 1 (hyperellipticModel.localRing2 b q) (curveForms i) := by
  have hloc : ∀ a ∈ chartLocalSubalgebra hyperellipticModel b q, a⁻¹ ∈ chartLocalSubalgebra hyperellipticModel b q ∨
      ∀ c ∈ chartLocalSubalgebra hyperellipticModel b q, (1 + c * a)⁻¹ ∈ chartLocalSubalgebra hyperellipticModel b q :=
    fun a ha => chart_local_inverse_dichotomy hyperellipticModel ha
  have hg := coord_ratio_mem_chart_local hyperellipticModel b q
  show IsRegularOn2 ℚ 1 1 (chartLocalSubalgebra hyperellipticModel b q : Set HyperellipticField) _
  set S := chartLocalSubalgebra hyperellipticModel b q
  fin_cases b
  · have h1 : curveX / 1 ∈ S := hg 1
    have h3 : hyperellipticRoot / 1 ∈ S := hg 3
    rw [div_one] at h1 h3
    exact forms_regular_of_local_x_y S hloc h1 h3 i
  · have h2 : curveX ^ 2 / curveX ∈ S := hg 2
    have h3 : hyperellipticRoot / curveX ∈ S := hg 3
    have hx : curveX ∈ S := by rwa [pow_two, mul_div_cancel_right₀ _ curve_x_ne_zero] at h2
    have hy : hyperellipticRoot ∈ S := by
      have := S.mul_mem h3 hx
      rwa [div_mul_cancel₀ _ curve_x_ne_zero] at this
    exact forms_regular_of_local_x_y S hloc hx hy i
  · have h0 : 1 / curveX ^ 2 ∈ S := hg 0
    have h3 : hyperellipticRoot / curveX ^ 2 ∈ S := hg 3
    have hx : curveX ∈ S := by
      have := S.sub_mem (pow_mem h3 2) (pow_mem h0 2)
      convert this using 1
      field_simp [curve_x_ne_zero]
      linear_combination -curve_y_sq_eq_curve_x_pow_five_add_one
    have hy : hyperellipticRoot ∈ S := by
      have := S.mul_mem h3 (pow_mem hx 2)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 curve_x_ne_zero)] at this
    exact forms_regular_of_local_x_y S hloc hx hy i
  · have h0 : 1 / hyperellipticRoot ∈ S := hg 0
    have h1 : curveX / hyperellipticRoot ∈ S := hg 1
    have h2 : curveX ^ 2 / hyperellipticRoot ∈ S := hg 2
    rw [one_div] at h0
    rcases hloc _ h0 with h | h
    · rw [inv_inv] at h
      have hx : curveX ∈ S := by
        have := S.mul_mem h1 h
        rwa [div_mul_cancel₀ _ curve_y_ne_zero] at this
      exact forms_regular_of_local_x_y S hloc hx h i
    · refine forms_regular_at_infinity S (by rwa [infinityParameter, ← div_eq_mul_inv]) (h _ (S.neg_mem h0))
        (h _ (S.smul_mem h0 _)) i

public theorem exists_general_type_model_dim_one : CurveModelExample := by
  refine ⟨HyperellipticField, inferInstance, inferInstance, hyperellipticModel,
    ⟨fun _ => curveX, curve_x_transcendence_basis⟩, 1, curveForms, ⟨?_, fun _ => curveX,
      curve_x_transcendence_basis.1, ?_⟩, fun i b q => curve_forms_regular_on_model i b q⟩
  · intro h
    have h' := congrArg tensorXFunctional h
    rw [map_zero] at h'
    change tensorXFunctional (hyperellipticRoot⁻¹ • tensorDifferential curveX) = 0 at h'
    rw [LinearMap.map_smul, tensor_x_functional_apply, differential_x_functional_dx, smul_eq_mul, mul_one] at h'
    exact inv_ne_zero curve_y_ne_zero h'
  · intro i
    fin_cases i
    show (curveX * hyperellipticRoot⁻¹) • tensorDifferential curveX = curveX • hyperellipticRoot⁻¹ • tensorDifferential curveX
    rw [smul_smul]

end ArithmeticCore.V.SchemeSetting2
