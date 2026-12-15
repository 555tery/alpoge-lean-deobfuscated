/- Reading edition
Represents elements of a generated field as fractions of integer polynomials and clears
denominators to obtain a monic generator equation for a finite extension.
-/

module
public import P.Vojta.D.DifferentialModelAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Derivations2

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def evaluatedFractionField : IntermediateField ℚ K where
  carrier := {z | ∃ a b : MvPolynomial (γ ⊕ ι) ℤ, evaluationHom2 c x b ≠ 0 ∧ evaluationHom2 c x b * z = evaluationHom2 c x a}
  mul_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul]
    linear_combination (evaluationHom2 c x b' * z') * h + evaluationHom2 c x a * h'
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    linear_combination evaluationHom2 c x b' * h + evaluationHom2 c x b * h'
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.num : MvPolynomial (γ ⊕ ι) ℤ), (r.den : MvPolynomial (γ ⊕ ι) ℤ), ?_, ?_⟩
    · rw [map_natCast]
      exact Nat.cast_ne_zero.2 r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast, Rat.cast_def]
      have : (r.den : K) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
      field_simp
  inv_mem' := by
    rintro z ⟨a, b, hb, h⟩
    by_cases hz : z = 0
    · exact ⟨0, 1, by simp, by simp [hz]⟩
    · have ha : evaluationHom2 c x a ≠ 0 := by rw [← h]; exact mul_ne_zero hb hz
      refine ⟨b, a, ha, ?_⟩
      rw [← h]
      field_simp

theorem mem_evaluatedFractionField {z : K} :
    z ∈ evaluatedFractionField c x ↔ ∃ a b, evaluationHom2 c x b ≠ 0 ∧ evaluationHom2 c x b * z = evaluationHom2 c x a :=
  Iff.rfl

theorem exists_fraction_of_mem_adjoin {z : K} (hz : z ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) :
    ∃ a b, evaluationHom2 c x b ≠ 0 ∧ evaluationHom2 c x b * z = evaluationHom2 c x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) ≤ evaluatedFractionField c x := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (mem_evaluatedFractionField c x).2 ⟨MvPolynomial.X i, 1, by simp, by simp [evaluationHom2]⟩
  exact (mem_evaluatedFractionField c x).1 (hle hz)

theorem eval_params_and_vars_mem_adjoin (b : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 c x b ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) := by
  induction b using MvPolynomial.induction_on with
  | C n => simp [evaluationHom2]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    have hi : evaluationHom2 c x (MvPolynomial.X i) = Sum.elim c x i := by simp [evaluationHom2]
    exact mul_mem hp (hi ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

theorem exists_common_denominator_of_coeffs (p : Polynomial K)
    (hp : ∀ k, ∃ a b, evaluationHom2 c x b ≠ 0 ∧ evaluationHom2 c x b * p.coeff k = evaluationHom2 c x a) :
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), evaluationHom2 c x q ≠ 0 ∧
      a.map (evaluationHom2 c x) = Polynomial.C (evaluationHom2 c x q) * p := by
  have key : ∀ s : Finset ℕ, ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      evaluationHom2 c x q ≠ 0 ∧
        a.map (evaluationHom2 c x) = Polynomial.C (evaluationHom2 c x q) * ∑ i ∈ s, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by simp, by simp⟩
    | insert j s hj ih =>
      obtain ⟨q, a, hq, ha⟩ := ih
      obtain ⟨aCoeff, bCoeff, hbj, hj'⟩ := hp j
      refine ⟨q * bCoeff, Polynomial.C bCoeff * a + Polynomial.C (q * aCoeff) * Polynomial.X ^ j,
        by rw [map_mul]; exact mul_ne_zero hq hbj, ?_⟩
      rw [Finset.sum_insert hj]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ha,
        map_mul]
      rw [← hj']
      simp only [map_mul]
      ring
  obtain ⟨q, a, hq, ha⟩ := key p.support
  exact ⟨q, a, hq, by rw [ha, ← p.as_sum_support_C_mul_X_pow]⟩

omit [CharZero K] in
theorem eval_at_root_eq_eval_map (t : K) (b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalCoeffPoly c x t b = (b.map (evaluationHom2 c x)).eval t := by
  unfold evalCoeffPoly
  rw [Polynomial.eval_map]

theorem exists_integral_generator_and_reprs : HasSimpleRootGenerator := by
  intro K _ _ γ ι c x hfin
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) with hL
  have := hfin
  have hRatRepr : ∀ z : L, ∃ a b, evaluationHom2 c x b ≠ 0 ∧ evaluationHom2 c x b * (z : K) = evaluationHom2 c x a :=
    fun z => exists_fraction_of_mem_adjoin c x z.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L K
  have hIntAlpha : IsIntegral L α := IsIntegral.of_finite L α
  have hMinpolyMonic : (minpoly L α).Monic := minpoly.monic hIntAlpha
  set minpolyMap := (minpoly L α).map (algebraMap L K) with hPolyDef5
  have hMonic8 : minpolyMap.Monic := hMinpolyMonic.map _
  obtain ⟨q, a, hq, ha⟩ := exists_common_denominator_of_coeffs c x minpolyMap (fun k => by rw [hPolyDef5, Polynomial.coeff_map]; exact hRatRepr _)
  set d := evaluationHom2 c x q with hd
  set θ := d * α with hθ
  have hlift : minpolyMap.scaleRoots d ∈ Polynomial.lifts (evaluationHom2 c x) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i minpolyMap.natDegree with hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, minpolyMap.natDegree - i = j + 1 := ⟨minpolyMap.natDegree - i - 1, by omega⟩
      refine ⟨a.coeff i * q ^ j, ?_⟩
      rw [hj, map_mul, map_pow, ← Polynomial.coeff_map, ha, Polynomial.coeff_C_mul, pow_succ, ← hd]
      ring
    · rcases hi.eq_or_lt with hi | hi
      · refine ⟨1, ?_⟩
        rw [← hi, Nat.sub_self, pow_zero, mul_one, hMonic8.coeff_natDegree, map_one]
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul, map_zero]
  have hScaleMonic : (minpolyMap.scaleRoots d).Monic := (Polynomial.monic_scaleRoots_iff d).2 hMonic8
  obtain ⟨W, hWLift, hDegEq, hWMonic⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hScaleMonic
  have hWMonic2 : W.Monic := hWMonic
  have hWEval : evalCoeffPoly c x θ W = 0 := by
    rw [eval_at_root_eq_eval_map, hWLift]
    have h := Polynomial.scaleRoots_eval₂_mul (p := minpolyMap) (RingHom.id K) α d
    simp only [RingHom.id_apply] at h
    change Polynomial.eval (d * α) (minpolyMap.scaleRoots d) = 0
    rw [show Polynomial.eval (d * α) (minpolyMap.scaleRoots d) = Polynomial.eval₂ (RingHom.id K) (d * α) (minpolyMap.scaleRoots d)
      from rfl, h]
    rw [show Polynomial.eval₂ (RingHom.id K) α minpolyMap = minpolyMap.eval α from rfl, hPolyDef5, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  have hDInvMem : d⁻¹ ∈ L := inv_mem (eval_params_and_vars_mem_adjoin c x q)
  have hAdjoinTop : IntermediateField.adjoin L {θ} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have hDNe : d ≠ 0 := hq
    have hAlphaEq : α = algebraMap L K ⟨d⁻¹, hDInvMem⟩ * θ := by
      change α = d⁻¹ * (d * α)
      field_simp
    rw [hAlphaEq]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self L θ)
  have hIntTheta : IsIntegral L θ := IsIntegral.of_finite L θ
  have hNatDegEq : (minpoly L θ).natDegree = (minpoly L α).natDegree := by
    rw [← IntermediateField.adjoin.finrank hIntTheta, ← IntermediateField.adjoin.finrank hIntAlpha, hAdjoinTop, hα]
  have hWDegree : W.degree = (minpoly L θ).degree := by
    rw [hDegEq, Polynomial.degree_scaleRoots, hPolyDef5, Polynomial.degree_map,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero hIntAlpha), Polynomial.degree_eq_natDegree (minpoly.ne_zero hIntTheta),
      hNatDegEq]
  have hWProp : IsMinimalForEvaluation c x θ W := by
    intro b hb hbEval k
    have hbl : b.map (evaluationHom2 c x) ∈ Polynomial.lifts (algebraMap L K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, eval_params_and_vars_mem_adjoin c x _⟩, rfl⟩
    obtain ⟨bL, hbL⟩ := (Polynomial.mem_lifts _).1 hbl
    rw [← Polynomial.coeff_map, ← hbL]
    by_cases h0 : bL = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have hAevalZero : Polynomial.aeval θ bL = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hbL, ← eval_at_root_eq_eval_map, hbEval]
      have hle := minpoly.degree_le_of_ne_zero L θ h0 hAevalZero
      have h1 : bL.degree ≤ b.degree := by
        rw [← Polynomial.degree_map bL (algebraMap L K), hbL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle.trans_lt (h1.trans_lt (hb.trans_eq hWDegree)))
  refine ⟨θ, W, hWMonic2, hWEval, ?_, hWProp, ?_⟩
  ·
    intro hProp
    have hN : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        have h1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hWMonic2 h
        rw [h1, eval_at_root_eq_eval_map, Polynomial.map_one, Polynomial.eval_one] at hWEval
        exact one_ne_zero hWEval
      · exact h
    have hlt : (Polynomial.derivative W).degree < W.degree := Polynomial.degree_derivative_lt hWMonic2.ne_zero
    have h := hWProp _ hlt hProp (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hN, hWMonic2.coeff_natDegree] at h
    rw [map_mul, map_one, one_mul, map_add, map_natCast, map_one] at h
    have hCastNe : ((W.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (W.natDegree - 1)
    exact hCastNe h
  ·
    intro y
    have hy : y ∈ IntermediateField.adjoin L {θ} := by rw [hAdjoinTop]; exact IntermediateField.mem_top
    have hy' : y ∈ Algebra.adjoin L {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIntTheta.isAlgebraic]
      exact hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hy'
    obtain ⟨q', a', hq', ha'⟩ := exists_common_denominator_of_coeffs c x (p.map (algebraMap L K))
      (fun k => by rw [Polynomial.coeff_map]; exact hRatRepr _)
    refine ⟨q', a', hq', ?_⟩
    rw [eval_at_root_eq_eval_map, ha', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def]

end ArithmeticCore.V.Derivations2
