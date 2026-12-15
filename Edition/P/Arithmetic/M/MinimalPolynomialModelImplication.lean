/- Reading edition
Derives a conditional model statement from an auxiliary hypothesis, beginning with
monicity of minimal polynomials of elements in the integral closure.
-/

module
public import P.Arithmetic.S.SpecializationViaFunctionalGraphs

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core MvPolynomial FunctionalGraphs

theorem model_lift_of_bounded_galois_field : ModelLiftOfBoundedGaloisField := by
  intro hS X b₀ b n s d F _ _ x₀ σ t 𝔽 S f R 𝓜 hF hn hP hH hδ hx hζ
  have mon : ∀ y : IntegralFunctionRing s, (minpoly (IntegerPolynomialRing s) y).Monic := fun y => minpoly.monic (integralClosure.isIntegral y)
  obtain ⟨L, fin, is_galois_of_algebraic_alg_closed, card, root, emb⟩ := hS F ((minpoly (IntegerPolynomialRing s) 𝔽.Θ).map (aeval t).toRingHom)
    ((mon _).map _).ne_zero
  have binaryEquiv : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fin }
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : IntegerPolynomialRing s →+* ℂ, χ₀ = 𝔽.χ.comp integralClosureInclusion := ⟨_, rfl⟩
  have ratIntegersEquivInt : (algebraMap ℚ ℂ).comp (aeval t).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have eL : (algebraMap L ℂ).comp (aeval fun i => (t i : L)).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have inj := (algebraMap L ℂ).injective
  have laurentEvalLinear : ∀ (q : Polynomial (IntegerPolynomialRing s)) (y : L),
      algebraMap L ℂ (q.eval₂ (aeval fun i => (t i : L)).toRingHom y) = q.eval₂ χ₀ (algebraMap L ℂ y) := fun q y => by
    rw [Polynomial.hom_eval₂, eL]
  have hEvalAeval2 : ∀ q : Polynomial (IntegerPolynomialRing s), 𝔽.χ (Polynomial.aeval 𝔽.Θ q) = q.eval₂ χ₀ (𝔽.χ 𝔽.Θ) := fun q => by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hχ₀]
  have hSizeBound10 : ∀ z : ℂ, (minpoly (IntegerPolynomialRing s) 𝔽.Θ).eval₂ χ₀ z = 0 → ∃ y : L, algebraMap L ℂ y = z := fun z hz =>
    ⟨⟨z, root z (by rwa [Polynomial.aeval_def, Polynomial.eval₂_map, ratIntegersEquivInt])⟩, rfl⟩
  have w0 : (minpoly (IntegerPolynomialRing s) 𝔽.Θ).eval₂ χ₀ (𝔽.χ 𝔽.Θ) = 0 := by rw [← hEvalAeval2, minpoly.aeval, map_zero]
  obtain ⟨ϑ, hComparisonStep⟩ := hSizeBound10 _ w0
  have totalCost : aeval t R.dl ≠ 0 := ne_zero_of_dvd_ne_zero hδ (map_dvd _ R.ne.2)
  have ne : ∀ {P : IntegerPolynomialRing s}, aeval t P ≠ 0 → χ₀ P ≠ 0 := fun h => ratIntegersEquivInt ▸ (map_ne_zero (algebraMap ℚ ℂ)).2 h
  have hAlgebraMapEq3 : algebraMap L ℂ (aeval (fun i => (t i : L)) R.dl) = χ₀ R.dl := DFunLike.congr_fun eL _
  have hDepL : aeval (fun i => (t i : L)) R.dl ≠ 0 := fun h => ne totalCost (by rw [← hAlgebraMapEq3, h, map_zero])
  have sep := R.sep 𝔽.χ (by have := ne hδ; rwa [hχ₀] at this)
  rw [← hχ₀] at sep
  have hMinpolyEval : (minpoly (IntegerPolynomialRing s) 𝔽.Θ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ = 0 :=
    inj (by rw [laurentEvalLinear, hComparisonStep, w0, map_zero])
  have val : ∀ φ, aeval (fun i => (t i : L)) R.dl * 𝓜.val Empty.elim t ϑ φ =
      (R.el φ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ := fun φ => by
    rw [ImportedModel.val, hP.el, hP.dl, evalConstraint_map_rename_inr, evalSum_rename_inr, mul_div_cancel₀ _ hDepL]
  have hSmulEq7 : ∀ φ (y : IntegralFunctionRing s) (g : ℤ), (g : FunctionFieldAlgebraicClosure s) * f φ = y →
      g * algebraMap L ℂ (𝓜.val Empty.elim t ϑ φ) = 𝔽.χ y := fun φ y g h => by
    have h1 : (g : IntegralFunctionRing s) * Polynomial.aeval 𝔽.Θ (R.el φ) = integralClosureInclusion R.dl * y := Subtype.ext (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubringClass.coe_intCast, ← R.rel, ← h, mul_left_comm])
    have h2 := congrArg 𝔽.χ h1
    have h3 : 𝔽.χ (integralClosureInclusion R.dl) = χ₀ R.dl := by rw [hχ₀, RingHom.comp_apply]
    rw [map_mul, map_mul, map_intCast, hEvalAeval2, ← hComparisonStep, ← laurentEvalLinear, ← val, map_mul, hAlgebraMapEq3, h3, mul_left_comm] at h2
    exact mul_left_cancel₀ (ne totalCost) h2
  have split : ∀ q : Polynomial (IntegerPolynomialRing s), (∀ z, (q.map χ₀).IsRoot z → ∃ y : L, algebraMap L ℂ y = z) →
      ((q.map (rename .inr).toRingHom).map (evalParameters Empty.elim fun i => (t i : L))).Splits := fun q h => by
    rw [Polynomial.map_map, eval_comp_rename_inr_eq_aeval]
    refine Polynomial.Splits.of_splits_map (algebraMap L ℂ) (IsAlgClosed.splits _) fun z hz => h z ?_
    rw [Polynomial.map_map, eL] at hz
    exact Polynomial.isRoot_of_mem_roots hz
  obtain ⟨Γ, hΓ, -, hWitness⟩ := exists_functional_graph_of_presentation R hDepL.isUnit hMinpolyEval val
  let e : (F →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] L) :=
    { toFun := fun τ => τ.codRestrict L.toSubalgebra (emb τ)
      invFun := fun τ => L.val.comp τ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨L, inferInstance, binaryEquiv, is_galois_of_algebraic_alg_closed, σ.trans e, ϑ, Γ, ⟨hH, ?_, fun φ => ?_, ?_, ⟨?_, fun φ => ?_⟩, ?_⟩, hΓ, hWitness,
    fun i => inj ?_, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) ?_ inj⟩
  · rwa [hP.dl, evalSum_rename_inr]
  · rw [hP.mp, Polynomial.map_map, eval_comp_rename_inr_eq_aeval, ← Polynomial.separable_map (algebraMap ℚ ℂ), Polynomial.map_map, ratIntegersEquivInt]
    exact (sep φ).1
  · refine card.trans ((Nat.factorial_le ?_).trans hn)
    exact Nat.add_le_add (Polynomial.natDegree_map_le.trans 𝔽.hΘ.2) hF.le
  · rw [hP.W]
    exact split _ fun z hz => hSizeBound10 z (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz)
  · rw [hP.mp]
    refine split _ fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := (sep φ).2 z hz
    obtain ⟨y, rfl⟩ := hSizeBound10 u (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hu)
    exact ⟨_, laurentEvalLinear _ y⟩
  · rwa [hP.W, evalConstraint_map_rename_inr]
  · have hStepAux5 : (𝔽.g₀ : FunctionFieldAlgebraicClosure s) ≠ 0 := Int.cast_ne_zero.2 𝔽.hg.1
    have h1 := hSmulEq7 (conjIndex i) (𝔽.y i) 𝔽.g₀ (by
      rw [hx, IntegralSpecializationData.conj]
      push_cast
      exact mul_div_cancel₀ _ hStepAux5)
    rw [(𝔽.hy i).2.2] at h1
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 𝔽.hg.1) h1
  · have h1 := hSmulEq7 rootOfUnityIndex 𝔽.ζ 1 (by rw [hζ, Int.cast_one, one_mul]; rfl)
    rw [Int.cast_one, one_mul] at h1
    exact h1 ▸ 𝔽.hζ.2.2

end ArithmeticCore.UniformSelection.PolyNorms
