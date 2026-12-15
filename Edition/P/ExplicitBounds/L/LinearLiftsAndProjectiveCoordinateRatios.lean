/- Reading edition
Establishes linear lifts of homomorphisms in exponential coordinates and derives
polynomial relations for projective coordinate ratios using local analytic representations
of sections.
-/

import P.ExplicitBounds.G.GaloisDescentOfAlgebraicHomomorphisms
import P.ExplicitBounds.U.UniformizationTransferAndTorsion
import P.ExplicitBounds.A.AnalyticLiftingOfProjectiveHomomorphisms
import P.ExplicitBounds.H.HermiteReductionAndPeriodicMeromorphy

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.AbelianVariety2.Abelian2

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem map_point_comp {K : AlgebraicIntermediateField} {A : AbelianVariety4 K} {R R' R'' : Type} [CommRing R]
    [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'')
      (P : Points2 A i) :
    Points2.mapPoints A ψ' h' (Points2.mapPoints A ψ h P) = Points2.mapPoints A χ h'' P := by
  subst w
  apply Points2.ext
  show CategoryTheory.CategoryStruct.comp (specMap3 ψ')
    (CategoryTheory.CategoryStruct.comp (specMap3 ψ) P.toSchemeHom) = _
  rw [← CategoryTheory.Category.assoc, specMap_comp4]
  rfl

variable {K : AlgebraicIntermediateField} {A : AbelianVariety4 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits ArithBounds.AbelianVariety2.Complex TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_algebraic_matrix_lift {F : AlgebraicIntermediateField} {B : AbelianVariety4 F}
    {φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B} (h : IsAlgebraicHom φ) (a : UniformizationChart A)
    (b : UniformizationChart B) :
    ∃ J : Matrix (Fin (dimension2 B)) (Fin (dimension2 A)) RationalAlgebraicClosure,
      ∀ (e : RationalAlgebraicClosure →+* ℂ) σ σ' (p : e.comp (algebraMap K RationalAlgebraicClosure) = σ)
      (p' : e.comp (algebraMap F RationalAlgebraicClosure) = σ') (u : _ →+ Points2 A σ)
        (v : _ →+ Points2 B σ'), IsNormalizedComplexUniformization a.t u → IsNormalizedComplexUniformization b.t v →
        ∀ z, valuation_controlled_extension h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := exists_jacobian_chart_of_dimension A
  have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : RationalAlgebraicClosure →+* ℂ := (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, hAux4⟩ := a.exp (e₀.comp (algebraMap K RationalAlgebraicClosure))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F RationalAlgebraicClosure))
  obtain ⟨c, hc⟩ := C.exists_section_derivative_matrix (C.zero_mem_iff_chart_origin_mem2.1 (u₀.map_zero ▸ hAux4.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] RationalAlgebraicClosure)) ⟶ geometricBaseChange A := pullback.lift
    (Affine.specMap5 (includeLeft (R := K) (S := K) (B := RationalAlgebraicClosure)).toRingHom ≫
      Complex.underlyingSchemeHom C.θ)
    (Affine.specMap5 (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show Complex.underlyingSchemeHom C.θ ≫ A.X.hom = Affine.specMap5
        (algebraMap K C.S) from Over.w C.θ,
        ← Affine.spec_map_comp, ← Affine.spec_map_comp]
      exact congrArg Affine.specMap5 (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : RationalAlgebraicClosure →+* Ω)
    (P : Points2 A (e.comp (algebraMap K RationalAlgebraicClosure)))
      (w : C.S ⊗[K] RationalAlgebraicClosure →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) →
        (∀ q, w (1 ⊗ₜ q) = e q) →
      P.toSchemeHom = Affine.specMap5 z ≫ Complex.underlyingSchemeHom C.θ →
        (valuation_controlled_extension h e rfl rfl P).toSchemeHom = Affine.specMap5 w ≫ j ≫ representingMorphism h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ representingMorphism h) (pullback.hom_ext ?_ ?_)
    · rw [quotient_local_point_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
        ← Affine.spec_map_comp, h3]
      exact congrArg (Affine.specMap5 · ≫ _) (RingHom.ext h1).symm
    · rw [quotient_local_point_snd, Category.assoc, pullback.lift_snd, ← Affine.spec_map_comp]
      exact congrArg Affine.specMap5 (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (Affine.specMap5 (productMap ((Algebra.ofId K RationalAlgebraicClosure).comp C.o)
    (AlgHom.id K RationalAlgebraicClosure)).toRingHom ≫
      j ≫ representingMorphism h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id RationalAlgebraicClosure) 0 _ ((Algebra.ofId K RationalAlgebraicClosure).comp C.o).toRingHom (by
      simp) (by simp)
      (congrArg Complex.underlyingSchemeHom C.one_eq_origin_comp_chart), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (Points2.mapPoints B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (Affine.specMap5 e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    section_fderiv_linear_combination (differential_span_base_change C.o fun a =>
      etale_differential_expansion (n := dimension2 A) C.o.toRingHom a 0) _ h0
        (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K RationalAlgebraicClosure), ?_⟩
  rintro e _ _ rfl rfl u v hu hWitness z
  obtain ⟨L, M, l1, routing_lower_bound, routing_index_count_le_two_pow_T⟩ := hc _ _ u (normalized_holomorphic_at_origin hu)
  obtain rfl := hu.deriv.unique routing_lower_bound
  obtain ⟨-, c2⟩ := det_unit_and_inverse_of_right_inverse routing_index_count_le_two_pow_T
  obtain ⟨Z, z0, hOneLeZ2, topGram, three_term_ratio_bound⟩ := C.exists_differentiable_chart_lift_at_zero (normalized_holomorphic_at_origin hu)
  obtain ⟨Y, one_le_y, y2⟩ : ∃ Y : _ → C.S ⊗[K] RationalAlgebraicClosure →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K RationalAlgebraicClosure)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, hOneLeZ2 x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have hCubeAux : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← one_le_y, ← y2 x, ← map_mul]
    simp
  have hTripleLeQuadruple : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [hCubeAux] using (topGram a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have hyPos : Y 0 = e.comp (productMap ((Algebra.ofId K RationalAlgebraicClosure).comp C.o)
    (AlgHom.id K RationalAlgebraicClosure)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hCubeAux, z0]
      | add a b h k => simp only [map_add, h, k]
  have hAuxiliary : ∀ᶠ x in 𝓝 0, (((valuation_controlled_extension h e rfl rfl).comp u) x).toSchemeHom = Affine.specMap5
    (Y x) ≫ j ≫ representingMorphism h :=
    three_term_ratio_bound.mono fun x hx => key e _ _ _ (one_le_y x) (y2 x) hx
  have hw : IsHolomorphicAtOrigin ((valuation_controlled_extension h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨k1_2, k2⟩ := section_value_differentiableAt_zero _ hTripleLeQuadruple (hAuxiliary.self_of_nhds ▸ hs) s
    exact ⟨(k1_2.and hAuxiliary).mono fun x hx => hx.2 ▸ hx.1,
      k2.congr_of_eventuallyEq (hAuxiliary.mono fun x hx => congrArg (evalSection2 · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.hTranslate6 _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact hWitness.mem)).2.hasFDerivAt
  refine ((normalized_uniformization_properties hWitness).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i =>
    ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.coordinate10 l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (three_term_ratio_bound.mono fun x hx => by simp only [hx, C.coordinate_section_value])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (hAuxiliary.mono fun x hx => congrArg (evalSection2 · b.U (b.t i)) hx), hc' i e _ Y hyPos y2 hTripleLeQuadruple,
      Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, one_le_y, ← k, StandardEtaleChart.coordinate10]

theorem linear_map_eq_zero_of_kills_torsion {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H]
    [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤)
      (d : torsionInput.HasIsolatedKernel u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ,
      smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ :=
    Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end ArithBounds.AbelianVariety2.Abelian2

end

section
open ArithBounds.Embedding6 ArithBounds.HolomorphicDivision
namespace ArithBounds.AbelianVariety2.Abelian2

open Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : AlgebraicIntermediateField} {A : AbelianVariety4 K} {σ : K →+* ℂ} {V : A.X.left.Opens}

theorem exists_local_section_quotient {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ Points2 A σ} (k : IsNormalizedComplexUniformization t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).toSchemeHom ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V ∧
          p z = q z * evalSection2 (u z).toSchemeHom V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).toSchemeHom (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := exists_open_of_affine_open_immersion2 (S := R) θ
  obtain ⟨r, hDivNe, hr⟩ := Metric.isOpen_iff.1 (k.hTranslate6 U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) :=
    ⟨(Affine.factor_through_affine_open (R := R) θ (u a).toSchemeHom (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self hDivNe) (Set.mem_univ x)))).choose⟩
  choose! Z hDataZ using fun z (m : z ∈ Metric.ball a r) =>
    Affine.factor_through_affine_open (R := R) θ (u z).toSchemeHom (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have hAnalytic2 : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((analytic_on_nhd_of_differentiable_on (k.hTranslate6 U s').1 (k.hTranslate6 U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [hDataZ z m]
        exact (section_value_comp_specMap h₁ _).2 s'
  refine ⟨r, hDivNe, fun b m v => ?_⟩
  obtain ⟨f, g, hAtZero3, e⟩ := section_value_locally_fraction (S := R) θ (z₀ := Z b) (hDataZ b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨hAnalytic2 g z n, hAnalytic2 f z n, fun q => hAtZero3
    ((hAnalytic2 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [hDataZ z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem section_value_meromorphic {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ Points2 A σ} (k : IsNormalizedComplexUniformization t u)
    (s : Γ(A.X.left, V)) :
      CoordinateBoundParameters.AnalyticLifting.isLocallyMeromorphic fun z => evalSection2 (u z).toSchemeHom V s := by
  choose r hDivNe h using exists_local_section_quotient k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a),
    ⊤ ≤ (u b).toSchemeHom ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (hDivNe a))
  have c : closure {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V} = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, hDivNe a, fun z q => by
      obtain ⟨b, hBase75, hNormSub3⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b hBase75 hNormSub3
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, hBase75, hNormSub3⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b hBase75 hNormSub3
  have := e a (Metric.mem_ball_self (hDivNe a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (hDivNe a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem exists_compact_coset_representatives {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end ArithBounds.AbelianVariety2.Abelian2

end

section
open ArithBounds.Embedding6 ArithBounds.HolomorphicDivision ArithBounds.CoordinateBoundParameters
namespace ArithBounds.AbelianVariety2.Abelian2

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

variable {K : AlgebraicIntermediateField} {A : AbelianVariety4 K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type}
    [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ Points2 A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : Points2 A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem ratio_eq_of_projectively_equal {x y : ι → ℂ} (h : torsionInput.IsProportional2 x y) (i j : ι) :
    x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem ne_zero_iff_of_projectively_equal {x y : ι → ℂ} (h : torsionInput.IsProportional2 x y) (j : ι) :
    x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem exists_polynomial_relation_for_ratios (k : IsNormalizedComplexUniformization t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : torsionInput.IsProjectiveUniformization π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : Points2 A σ, ⊤ ≤ Q.toSchemeHom ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r =>
          evalSection2 Q.toSchemeHom V (t r)) P = 0 := by
  classical
  have complexDimension2 : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have logDetDefect : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp complexDimension2) i
  have hAnalytic2 : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    analytic_on_nhd_of_differentiable_on isOpen_univ (logDetDefect i).differentiableOn a trivial
  obtain ⟨C, hC, remaining_condition⟩ := exists_compact_coset_representatives s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          evalSection2 (u z).toSchemeHom V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          evalSection2 (u z).toSchemeHom V (t r)) P = 0 := fun p => by
    refine CoordinateBoundParameters.AnalyticLifting.exists_polynomial_relation_of_periodic (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact CoordinateBoundParameters.AnalyticLifting.isLocallyMeromorphic_div (hAnalytic2 p.1) (hAnalytic2 p.2)
      | some r => exact section_value_meromorphic k (t r)
    · obtain ⟨y, hy, m⟩ := remaining_condition z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, ratio_eq_of_projectively_equal b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, ratio_eq_of_projectively_equal b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none =>
    exact (hAnalytic2 i z).continuousAt.div (hAnalytic2 j z).continuousAt ((ne_zero_iff_of_projectively_equal b j).1 n)
  | some r =>
    exact ((k.hTranslate6 V (t r)).2.differentiableAt ((k.hTranslate6 V (t r)).1.mem_nhds hQ)).continuousAt

theorem exists_conjugate_matrix_lift (k : IsNormalizedComplexUniformization t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : torsionInput.IsProjectiveUniformization π f)
    (e' : torsionInput.IsProjectiveUniformization π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ}
      (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → torsionInput.IsProportional2 (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, Points2.mapPoints A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := exists_polynomial_relation_for_ratios k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ :=
    CoordinateBoundParameters.AnalyticLifting.exists_matrix_lift_of_ratio_relation2 e'
    (m.comp (κ.comp ((Points2.mapPoints A _ c').comp u)))
    (τ := fun z r => evalSection2 (u z).toSchemeHom V (t r)) (analyticAt_pi_iff.2 fun j =>
      analytic_on_nhd_of_differentiable_on (k.hTranslate6 V (t j)).1 (k.hTranslate6 V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.hTranslate6 V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := section_value_comp_specMap hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.hSurj28 (κ (Points2.mapPoints A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (ne_zero_iff_of_projectively_equal p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (Points2.mapPoints A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (ratio_eq_of_projectively_equal p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : Points2.mapPoints A _ c' (u x) = Q := by
    rw [← hx, map_point_comp (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply Points2.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.toSchemeHom = _
    simp
  rw [← this]
  rfl

end ArithBounds.AbelianVariety2.Abelian2

end
