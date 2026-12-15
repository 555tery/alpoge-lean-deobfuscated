/- Reading edition
Defines analytic theta correspondences and torsion actions, then uses projective variety
realizations and complex uniformization to construct correspondences for field
automorphisms.
-/

import P.ExplicitBounds.U.UniformizationAndGeometricTorsion
import P.ExplicitBounds.G.GaloisDescentAndThetaImageEquations
import P.ExplicitBounds.P.ProjectivePointLawsAndMorphismGluing
import P.ExplicitBounds.T.ThetaCoordinatesAndPeriodParametrization

section

open ArithBounds.ThetaUniformization ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters.Torsion7

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : AlgebraicIntermediateField}
  {e : RationalAlgebraicClosure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (RealCoordinatePair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g))}

structure ThetaCorrespondence (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g →
    ℂ))
    (K : AddSubgroup (RealCoordinatePair (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g))) :
      Prop where
  sg : IsPeriodMatrix Ω
  hLatticeMem4 : IsFullLattice Λ
  le : K ≤ standardLattice g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ standardLattice g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  hTranslate6 : ∀ x, ∃ q : (Fin g → ℂ) → BoundedCoordinatePair (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (thetaCoordinates 4 Ω a b)) = c • q z

def HasLocalThetaRepresentatives (Ω : Matrix (Fin g) (Fin g) ℂ) (j : RealCoordinatePair (Fin g) →+ A)
    (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → BoundedCoordinatePair (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → periodMap Ω a' = z → ∃ c : ℂ,
      (fun b => σ (thetaCoordinates 4 Ω a b)) = c • q z

structure ThetaAction (Ω : Matrix (Fin g) (Fin g) ℂ) (j : RealCoordinatePair (Fin g) →+ A)
    (φ : pointwiseFixingSubgroup (e '' M) →* Module.End ℤ A) : Prop where
  sg : IsPeriodMatrix Ω
  ker : j.ker ≤ standardLattice g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ standardLattice g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset RationalAlgebraicClosure, ∀ σ : pointwiseFixingSubgroup (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  hTranslate6 : ∀ σ, HasLocalThetaRepresentatives Ω j σ.1 (φ σ)

structure AlgebraicThetaAction {n : Type} [Fintype n] [DecidableEq n] (E : ℚ →
    RationalAlgebraicClosure) (θ : RationalCoordinatePair n → RationalAlgebraicClosure)
    (Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, respectsThetaAndPairingOnTorsion E θ g.1 N U ∧ ∀ a : RationalCoordinatePair n,
    N • a ∈ integerLattice2 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset RationalAlgebraicClosure, ∀ g : absoluteFixingGroup M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end ArithBounds.CoordinateBoundParameters.Torsion7

end

section

section
open ArithBounds.AbelianVariety2
namespace ArithBounds.CoordinateBoundParameters.Torsion7

open Filter Topology CategoryTheory AlgebraicGeometry ArithBounds.AbelianVariety2.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_jacobian_uniformization {F : Type} [Field F] {n : ℕ} {A : AbelianVariety4 F}
    (C : StandardEtaleChart A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ Points2 A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left,
        W)),
        ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).toSchemeHom ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => evalSection2 (u x).toSchemeHom W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, hPt⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = AbelianVariety2.Complex.specOverMap2 o ≫ C.θ := by
    rw [hPt, AbelianVariety2.Complex.spec_over_map_comp, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := exists_etale_coordinate_chart (n := n) o
  have prodB : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have b1 : e₀.symm 0 = o := by rw [← prodB, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3⟩ :
    ∃ e : OpenPartialHomeomorph (AbelianVariety2.Complex.specOverField F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (AbelianVariety2.Complex.specOverMap2 w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = AbelianVariety2.Complex.specOverMap2 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (AbelianVariety2.Complex.is_open_embedding_affine_chart C.θ),
      ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (AbelianVariety2.Complex.is_open_embedding_affine_chart
        C.θ), fun _ => rfl⟩
  have hAnalytic2 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : AbelianVariety2.Complex.specOverField F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ),
        (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      AbelianVariety2.Complex.specOverMap2 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (AbelianVariety2.Complex.specOverMap2 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hDataZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      AbelianVariety2.Complex.local_chart_fraction_formula C.θ h
      (congrArg AbelianVariety2.Complex.underlyingSchemeHom (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((hDataZ (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div
        ((hDataZ f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S
        (.X l))))).congr ?_
    filter_upwards [(hDataZ f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsAnalyticGroupChart e := ⟨e1, by rw [ho, e2, prodB], by
    simp only [e3, AbelianVariety2.Complex.mul_eq_product_map_comp]
    refine hAnalytic2 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← AbelianVariety2.Complex.mul_eq_product_map_comp, Prod.fst_zero, Prod.snd_zero, b1, ← ho,
          _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := AbelianVariety2.Complex.compact_space_of_proper2 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := AbelianVariety2.Complex.exists_analytic_abelian_variety_chart A
  obtain ⟨u, u1, hLeMul3, hLeU, ⟨k, hEval65, hApplied8, hLower8⟩, -⟩ := exists_exponential_with_lattice hc hd
  have chainDim : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [hApplied8]; exact (a3 a).differentiableAt)
      hLower8.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ AbelianVariety2.Complex.underlyingSchemeHom (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ AbelianVariety2.Complex.underlyingSchemeHom (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x =>
          evalSection2 (AbelianVariety2.Complex.underlyingSchemeHom (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := AbelianVariety2.Complex.exists_affine_chart_at_field_point (u z).toMul
    have ev_one_of_mem_open : ∀ᶠ x in 𝓝 0, AbelianVariety2.Complex.underlyingSchemeHom (u (z + x)).toMul = Affine.specMap5
      (productMap w (e₀.symm (k x))).toRingHom ≫
        AbelianVariety2.Complex.underlyingSchemeHom ((AbelianVariety2.Complex.specOverMap2 includeLeft ≫ κ) *
          (AbelianVariety2.Complex.specOverMap2 includeRight ≫ C.θ)) := hEval65.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, e3, AbelianVariety2.Complex.mul_eq_product_map_comp]; rfl
    obtain ⟨hFirstProduct, hSecondProduct⟩ :=
      section_value_differentiableAt_zero (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (chainDim b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← ev_one_of_mem_open.self_of_nhds, add_zero]; exact hz) s
    have tendsto_complex_line_zero : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tendsto_complex_line_zero.eventually (ev_one_of_mem_open.and hFirstProduct)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ hSecondProduct)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tendsto_complex_line_zero.eventually ev_one_of_mem_open).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (evalSection2 · W s) hx
  exact ⟨u, u1, hLeMul3, hLeU, key⟩

end ArithBounds.CoordinateBoundParameters.Torsion7

end

section
open ArithBounds.AbelianVariety2 ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.ThetaAlgebraization
namespace ArithBounds.CoordinateBoundParameters.Torsion7

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : AlgebraicIntermediateField}
  {e : RationalAlgebraicClosure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (RealCoordinatePair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g))}

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj in
theorem exists_variety_of_projective_descent {F k G J : Type} [Field F] [Field k] [IsAlgClosed k]
    [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : IsIrreducibleProjectiveImage x) (ρ : pointwiseFixingSubgroup (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : hasSubtractionLaws
      (RingHom.id k) x) :
    ∃ (A : AbelianVariety4 F) (c : ProjectiveCoordinateCover A.X J) (Θ : Points2 A i ≃+ G), ∀ P,
      c.HasProjectiveCoords P.toSchemeHom (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → pointwiseFixingSubgroup (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have scaleChain : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have lift2 : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := scaleChain (f g.symm) a
    obtain ⟨v, -, hWitness⟩ := scaleChain (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← hWitness]
    exact (g.apply_symm_apply _).symm.trans this
  have firstCost : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := scaleChain (f g) (ρ (f g.symm) a)
      rwa [lift2] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ :=
    exists_proper_integral_projective_model2 (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := integral_finite_type_tensor X X
  obtain ⟨_, _⟩ := integral_finite_type_tensor (X ⊗ X) X
  have combinedGeneratorSystem : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      meetsEveryLocallyClosed ((·.left) '' (Set.univ : Set (specOver3 i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact geometric_points_meet_locally_closed _ T
  have hJoint5 := multihomogeneous_laws_galois_descent (k := F) law fun g a =>
    ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact firstCost g a.1
    · exact firstCost g a.2, by
    simpa only [← map_sub] using (firstCost g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := exists_morphism_of_local_coordinates c (combinedGeneratorSystem (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (exists_local_subtraction_sections2 h₁ ![fst X X, snd X X] hJoint5 P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l =>
      IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := scaleChain (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ :=
      ProjectiveCoordinateCover.HasProjectiveCoords.descend4 c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.coordinates_iff_unit_smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := exists_group_object_of_subtraction2 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => over_hom_ext_of_points (combinedGeneratorSystem X) fun P _ => e P) fun f g e =>
      over_hom_ext_of_points (combinedGeneratorSystem _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem exists_variety_of_theta_parametrization {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : ThetaParametrization (RingHom.id ℂ) Λ X) :
    ∃ (A : AbelianVariety4 ℂ) (c : ProjectiveCoordinateCover A.X J) (u : E →+ Points2 A (RingHom.id ℂ)),
      Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.HasProjectiveCoords (u z).toSchemeHom (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ :=
    exists_variety_of_projective_descent (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.exists_smul_of_homogeneous_equations hy fun p d hp k => H p fun a c =>
        (eval2_smul_of_is_homogeneous hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, hEval65⟩, b, d, hApplied8⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.exists_torsion_mul_eval_ne_zero2 ⟨_, c, hEval65⟩ ⟨_, d, hApplied8⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, hStep16⟩ := h.additionLawsExistIff (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := hStep16 fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.coordinates_iff_unit_smul.2 ⟨Units.mk0 d d0, e⟩

theorem full_lattice_of_period_preimage (h : IsPeriodMatrix Ω) (k : ∀ a, periodMap Ω a ∈ Λ ↔
    a ∈ standardLattice g) : IsFullLattice Λ := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by
        simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := mem_standard_lattice_iff_int_pair.1 ((k a).1 hz)
    have e' : ‖integerToRealPair l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (mem_standard_lattice_iff_int_pair.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [integerToRealPair, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [integerToRealPair, Pi.single_apply]⟩

open CategoryTheory in
theorem exists_theta_correspondence (h : IsPeriodMatrix Ω) (σ : RingAut ℂ) :
    ∃ Λ G, ThetaCorrespondence Ω σ Λ (standardLattice g) G := by
  obtain ⟨Λ, k, hPowLe10⟩ := exists_theta_parametrization h
  obtain ⟨A, c, u₀, u1, rfl, hLeU⟩ := exists_variety_of_theta_parametrization hPowLe10
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  obtain ⟨n, ⟨C⟩⟩ := exists_standard_etale_chart A
  obtain ⟨u, hu, hEval65, hApplied8, hLower8⟩ := exists_jacobian_uniformization C (σ : ℂ →+* ℂ)
  let m := Points2.mapPoints A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := map_points_injective_of_fields A _ rfl
  have rho_inv_mul_rho : Function.Surjective m := fun Q =>
    ⟨Points2.mapPoints A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q,
      Points2.ext (by
      change specMap3 _ ≫ specMap3 _ ≫ Q.toSchemeHom = Q.toSchemeHom
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (division_and_torsion_of_lattice hu hEval65 hApplied8 two_ne_zero).2
    have b := (division_and_torsion_of_lattice (u := m.comp u₀) (rho_inv_mul_rho.comp u1)
      (km ▸ (full_lattice_of_period_preimage h k).1)
      (km ▸ (full_lattice_of_period_preimage h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : RealCoordinatePair (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨hEval65, hApplied8⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((rho_inv_mul_rho.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.exists_projective_coords_of_local_ring (u x).toSchemeHom
  refine ⟨fun z b => evalSection2 (u z).toSchemeHom (c.U j) (c.t j b), ?_⟩
  filter_upwards [(hLower8 x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (hLower8 z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).toSchemeHom = specMap3 (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).toSchemeHom :=
    congrArg Points2.toSchemeHom e
  have := (e' ▸ (hLeU (P a)).map c (σ : ℂ →+* ℂ)).chart_iff_is_unit_and_coords_eq c j
  rw [h.theta_coords_eq_phase_smul, ← hP]
  generalize expPiI _ = t
  refine ⟨σ t * σ (holomorphicThetaCoordinates 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end ArithBounds.CoordinateBoundParameters.Torsion7

end

end
