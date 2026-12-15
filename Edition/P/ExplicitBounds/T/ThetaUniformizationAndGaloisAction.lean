/- Reading edition
Constructs complex uniformizations of abelian varieties and proves compatibility of
level-four theta coordinates and linearly induced homomorphisms with suitable field
automorphisms.
-/

import P.ExplicitBounds.A.AlgebraicDescentOfComplexHomomorphisms
import P.ExplicitBounds.C.ConjugateThetaFunctionsAndPairings

section
open ArithBounds.ThetaUniformization ArithBounds.IsDecidableDiophantine ArithBounds.Embedding6 ArithBounds.HolomorphicDivision ArithBounds.CoordinateBoundParameters
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K F M M' : AlgebraicIntermediateField} {A : AbelianVariety4 K} {B : AbelianVariety4 F} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealCoordinatePair (Fin g) →+ ComplexPoints2 A e}
  {j' : RealCoordinatePair (Fin g') →+ ComplexPoints2 B e} {X : AlgebraicThetaModel M e ε (Fin g)}
    {Y : AlgebraicThetaModel M' e ε (Fin g')}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {π' : RationalCoordinatePair (Fin g') →+ AlgebraicPoints2 B}

theorem IsPeriodUniformization.exists_local_conjugate_theta_lift (h : IsPeriodUniformization A Ω j)
    {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → BoundedCoordinatePair (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a',
      IsConjugatePoint j σ a a' →
      periodMap Ω a' = z → ∃ c : ℂ, (fun b => σ (thetaCoordinates 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, hNNe6, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.exists_period_map_equiv
  obtain ⟨Λ, l1, hDecomp45⟩ := exists_theta_parametrization sg
  obtain ⟨hEval65, m, m0, hApplied8⟩ := h.ker
  have hDivMul2 : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit hNNe6), one_mulVec]
  have hInvMulVec : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hNNe6), one_mulVec]
  have hJ12 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, hDivMul2]⟩
  let S := Points2.mapPoints A (σ : ℂ →+* ℂ) (complex_aut_comp_fixes_subfield_embedding hσ)
  let S' := Points2.mapPoints A (σ.symm : ℂ →+* ℂ)
    (complex_aut_comp_fixes_subfield_embedding (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).toSchemeHom = specMap3 (σ : ℂ →+* ℂ) ≫ y.toSchemeHom := fun _ => rfl
  have hS' : ∀ y, (S' y).toSchemeHom = specMap3 (σ.symm : ℂ →+* ℂ) ≫ y.toSchemeHom :=
    fun _ => rfl
  have tripleNormLimit : ∀ y, S (S' y) = y := fun y => Points2.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have isFormula_vector_eq : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ thetaCoordinates 4 Ω a = c • holomorphicThetaCoordinates 4 Ω (P a) :=
    fun a =>
    ⟨_, exp_pi_i_ne_zero _, hP ▸ sg.theta_coords_eq_phase_smul 4 a⟩
  have diagScale : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : RealCoordinatePair (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) hNNe6).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ periodMap Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, period_map_smul, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q hQNe15 hQ using fun i k : BoundedCoordinatePair (Fin g) 4 =>
    section_ratio_polynomial_relation hu (isFullLattice_map_equiv A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (hApplied8 l hl)))
    (y := fun z => ![holomorphicThetaCoordinates 4 Ω (N⁻¹ *ᵥ z) i,
      holomorphicThetaCoordinates 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 hDecomp45.diff _).comp (diagScale _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := theta_four_lattice_translation sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (diagScale _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + periodMap Ω (m • l) from by
        rw [mulVec_add, ← hInvMulVec (periodMap Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact hQNe15 i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => evalSection2 (u x).toSchemeHom U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have pt0 := (hu.hTranslate6 U 0).1
  have hAnalyticOn2 := analytic_on_nhd_of_differentiable_on pt0 (differentiableOn_pi.2 fun i =>
    (hu.hTranslate6 U (t i)).2)
  have hDeltaTau : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).toSchemeHom ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (hAnalyticOn2 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).toSchemeHom ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
  have o₁ : IsOpen W₀ := (hDeltaTau C).continuousOn.isOpen_inter_preimage pt0 isOpen_compl_singleton
  obtain ⟨x₀, hx₀⟩ : W₀.Nonempty := by
    have a1 := (hAnalyticOn2 0 hu.mem).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) :
        (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := by
      have : fderiv ℂ τ 0 = _ := hu.deriv.fderiv
      change HasStrictFDerivAt τ (fderiv ℂ τ 0) 0 at a1
      rwa [this] at a1
    obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1
      (a2.map_nhds_eq_of_equiv ▸ image_mem_map (m := τ) (pt0.mem_nhds hu.mem))
    by_contra n
    refine C0 (MvPolynomial.funext_set (fun i => Metric.ball (τ 0 i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)) fun y hy => ?_)
    obtain ⟨x, x1, rfl⟩ := he (show y ∈ _ by rwa [ball_pi _ e0])
    exact by_contra fun c => n ⟨x, x1, c⟩
  let G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (hBase75 : _ = _) => by simp [a1, hBase75]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (RingHom.pi ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ :=
    exists_local_holomorphic_lift2 (addition_law_two_ringAut
    (theta_four_addition_law sg) σ) G (standardLattice g)
    (fun z => (hJ12 (S' (j (P.symm z)))).imp fun a ha => (congrArg S ha).trans (tripleNormLimit _))
    (fun a b => by
      obtain ⟨c, c0, hc⟩ := isFormula_vector_eq a
      obtain ⟨c', hCNeZero, hc'⟩ := isFormula_vector_eq b
      rw [← l1, ← hP, map_sub, ← hDecomp45.inj]
      refine ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * (σ.symm d * c'), ?_⟩, fun ⟨d, hd⟩ =>
        ⟨σ (c * d * c'⁻¹), funext fun i => ?_⟩⟩
      · rw [mul_smul, mul_smul, ← hc', eq_inv_smul_iff₀ c0, ← hc]
        exact funext fun i => σ.injective (by simpa using congrFun hd i)
      · simp only [hc, hc', hd, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        field_simp)
    (fun a (ha : _ = _) => hEval65 (map_points_injective_of_fields _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v hWitness => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := hDecomp45.exists_smul_of_homogeneous_equations (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) :=
                fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := isFormula_vector_eq a
            refine (eval_smul_of_homogeneous17 (r1.map _) _ _).trans (mul_eq_zero_of_right _
              ((k _).trans ?_))
            rw [hc, eval_smul_of_homogeneous17 r1, show MvPolynomial.eval _ r = 0 from r2 _,
              mul_zero, map_zero])
            (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) hWitness
          refine σ.injective (((k _).symm.trans ?_).trans (map_zero σ).symm)
          simpa using this
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨c', c0, hc⟩ := isFormula_vector_eq a
      refine ⟨a, σ (c * c'⁻¹), funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, hc, ← σ.symm_apply_eq, congrFun e i]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp)
    (W := (fun x => N *ᵥ x) ⁻¹' W₀) (o₁.preimage (diagScale N).continuous)
    ⟨N⁻¹ *ᵥ x₀, Set.mem_preimage.2 ((hDivMul2 x₀).symm ▸ hx₀)⟩
    (fun i k => (p i k).map (RingHom.pi ev))
    (fun i k n => by
      rw [Polynomial.coeff_map]
      exact (hDeltaTau _).comp (diagScale N).differentiableOn fun x hx => hx.1)
    (fun i k z hz c => hz.2 (by
      have := congrArg (Polynomial.coeff · (p i k).natDegree) c
      simp only [Polynomial.map_map, e1, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      change ev z C = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i, k)) this))
    (fun i k z a hz (ha : _ = _) hi => by
      obtain ⟨c, c0, hc⟩ := isFormula_vector_eq a
      have m1 : (u (N *ᵥ z)).toSchemeHom = specMap3 (σ : ℂ →+* ℂ) ≫
        (u (N *ᵥ periodMap Ω a)).toSchemeHom := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ :=
        section_value_comp_complex_specMap (σ : ℂ →+* ℂ) (u (N *ᵥ periodMap Ω a)).toSchemeHom U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [hInvMulVec]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans
        (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, hInvMulVec, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact Points2.ext e1

theorem IsPeriodUniformization.local_theta_compatibility (h : IsPeriodUniformization A Ω j) {σ : RingAut ℂ}
    (hσ : ∀ z ∈ K, σ (e z) = e z) :
    Torsion7.HasLocalThetaRepresentatives Ω j σ (complexPointAutAction A hσ) :=
      fun x => (h.exists_local_conjugate_theta_lift hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((conjugate_point_iff_action_eq hσ).2 c)⟩

theorem IsPeriodUniformization.surjective (h : IsPeriodUniformization A Ω j) : Function.Surjective j :=
    fun y => by
  obtain ⟨U, t, u, N, hu, hNNe6, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_period_map_equiv
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit hNNe6), one_mulVec]⟩

theorem exists_theta_uniformization (A : AbelianVariety4 K) (e : RationalAlgebraicClosure →+* ℂ)
    (h : dimension2 A = g) :
    ∃ (Ω : _) (j : RealCoordinatePair (Fin g) →+ ComplexPoints2 A e), IsPeriodUniformization A Ω j := by
  subst h
  obtain ⟨c⟩ := uniformization_chart_exists K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K RationalAlgebraicClosure))
  have k := uniformization_kernel_is_lattice _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := exists_positive_integral_form hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, hEval65, hApplied8, -⟩ := Torsion7.exists_normalized_period_matrix k h1 h2
  obtain ⟨P, hP⟩ := s.exists_period_map_equiv
  rw [← hP] at hEval65 hApplied8
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨hEval65, m, m0, hApplied8⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.ThetaAlgebraization ArithBounds.CoordinateBoundParameters
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K F M M' : AlgebraicIntermediateField} {A : AbelianVariety4 K} {B : AbelianVariety4 F} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealCoordinatePair (Fin g) →+ ComplexPoints2 A e}
  {j' : RealCoordinatePair (Fin g') →+ ComplexPoints2 B e} {X : AlgebraicThetaModel M e ε (Fin g)}
    {Y : AlgebraicThetaModel M' e ε (Fin g')}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {π' : RationalCoordinatePair (Fin g') →+ AlgebraicPoints2 B}

private theorem fix_torsion_of_fix_algebraic_closure {σ : RingAut ℂ} (k : ∀ z,
    σ (e z) = e z) {Q : ComplexPoints2 A e} (h : IsOfFinAddOrder Q) :
    complexPointAutAction A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ :=
    complex_torsion_lifts_to_geometric
    (algebraically_closed_torsion_of_geom geometric_division_and_torsion) rfl m₀.ne' q
  exact map_point_comp (RingHom.ext k) _ _ rfl P

theorem IsPeriodUniformization.is_torsion_of_nsmul_mem_lattice (h : IsPeriodUniformization A Ω j) {a} {n : ℕ} (n0 : n ≠ 0)
    (k : n • a ∈ standardLattice g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem IsPeriodUniformization.conjugate_theta_projectively_equal (h : IsPeriodUniformization A Ω j) {c : ℂ}
    {θ : RationalCoordinatePair (Fin g) → RationalAlgebraicClosure} (m : ComplexThetaRealization e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : complexPointAutAction A (fun z _ => k z) (j a) = j a') :
    torsionInput.IsProportional2 (σ ∘ holomorphicThetaCoordinates 4 Ω (periodMap Ω a))
      (holomorphicThetaCoordinates 4 Ω (periodMap Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, hDecomp45⟩ := exists_theta_parametrization s
  obtain ⟨P, hP⟩ := s.exists_period_map_equiv
  obtain ⟨q, hq⟩ := h.local_theta_compatibility (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (thetaCoordinates 4 Ω b i)) ≠ 0 :=
    (addition_law_two_ringAut (theta_four_addition_law s) σ).ne
  have key : ∀ i l, q (P a') i * holomorphicThetaCoordinates 4 Ω (P a') l = q
    (P a') l * holomorphicThetaCoordinates 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (hDecomp45.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (dense_torsion_pairs a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := exists_rational_pair_of_torsion r
    obtain ⟨n, n1, hFirstBound4⟩ := exists_nsmul_mem_lattice b
    obtain ⟨d, hd⟩ :=
      w _ _ (fix_torsion_of_fix_algebraic_closure k (h.is_torsion_of_nsmul_mem_lattice n1
      (nsmul_rat_pair_mem_lattice_iff.2 hFirstBound4))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, thetaCoordinates 4 Ω (rationalToRealPair b) i = c * e (rationalThetaCoordinates 4 ε θ b i) :=
      fun i => by
      rw [← rational_theta_coordinates_eq, rationalThetaCoordinates, rationalThetaCoordinates, map_mul, m.ex, m.hFourier,
        mul_left_comm]
    have v' := s.theta_coords_eq_phase_smul 4 (rationalToRealPair b)
    generalize hx : expPiI _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ exp_pi_i_ne_zero _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hDecomp45.ne (P a'))
  replace hl : holomorphicThetaCoordinates 4 Ω (P a') l ≠ 0 := hl
  have v' := s.theta_coords_eq_phase_smul 4 a
  generalize hx : expPiI _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ exp_pi_i_ne_zero _)
  have E : σ ∘ holomorphicThetaCoordinates 4 Ω (periodMap Ω a) =
      (d * q (P a') l / (σ x * holomorphicThetaCoordinates 4 Ω (P a') l)) • holomorphicThetaCoordinates 4 Ω
        (periodMap Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination holomorphicThetaCoordinates 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => hDecomp45.ne (periodMap Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem IsPeriodUniformization.linear_hom_commutes_with_galois (h : IsPeriodUniformization A Ω j)
    (h' : IsPeriodUniformization B Ω' j') {c : ℂ} {θ : RationalCoordinatePair (Fin g') →
    RationalAlgebraicClosure} (m : ComplexThetaRealization e Ω' c ε θ)
    {f : ComplexPoints2 A e →+ ComplexPoints2 B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', periodMap Ω' a' = N *ᵥ periodMap Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) :
      f (complexPointAutAction A (fun z _ => k z) Q) = complexPointAutAction B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, hNonneg2, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_period_map_equiv
  obtain ⟨P', hP'⟩ := h'.sg.exists_period_map_equiv
  obtain ⟨Λ, l1, hDecomp45⟩ := exists_theta_parametrization h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : torsionInput.IsProjectiveUniformization p (holomorphicThetaCoordinates 4 Ω') :=
    ⟨QuotientAddGroup.mk'_surjective Λ, hDecomp45.diff, hDecomp45.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ =>
      ⟨c, theta_smul_scalar_ne_zero hDecomp45 e, e⟩⟩
      (hDecomp45.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, hDecomp45.vanishing4,
    hDecomp45.exists_compact.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have hBoxOrth : ∀ a, p (P' a) = 0 ↔ a ∈ standardLattice g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : ComplexPoints2 B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.surjective)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (hBoxOrth a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have hCompat9 : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.surjective R
    rw [← map_nsmul, hn a ((hBoxOrth a).1 ((hκ a).symm.trans z))]
  have vanish_of_weight_sum : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.hSurj28 y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (complexPointAutAction B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv vanish_of_weight_sum)
      ⟨κ.comp (complexPointAutAction B fun z _ => k z), fun R z =>
        (congrArg κ (fix_torsion_of_fix_algebraic_closure k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, hCompat9 R z⟩))).trans z⟩⟩
  have sp := (uniformization_kernel_is_lattice _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ hNonneg2.isUnit,
      one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ :=
    exists_conjugate_matrix_lift hu sp em em kf (complex_aut_comp_fixes_subfield_embedding fun z _ =>
    k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.surjective (complexPointAutAction B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.conjugate_theta_projectively_equal m k q.symm
    obtain ⟨y, hyPos, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 hyPos, by rw [e1, e2, smul_smul]⟩
  have z := linear_map_eq_zero_of_kills_torsion sp em.isolated_kernel (L := N'.mulVecLin -
    (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply,
      ← hN _ x (fix_torsion_of_fix_algebraic_closure k w),
      ← kf, AddMonoidHom.comp_apply, hμ, fix_torsion_of_fix_algebraic_closure k (f.isOfFinAddOrder w),
        sub_self]
  obtain ⟨a, rfl⟩ := h.surjective Q
  obtain ⟨x, hx⟩ := hu.surj (complexPointAutAction A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := hCompat9 _ this
  simp only [smul_sub, ← map_nsmul, Torsion7.nsmul_inv_nat_smul n0] at this
  exact (sub_eq_zero.1 this).symm

end ArithBounds.AbelianVariety2.Abelian2

end

end
