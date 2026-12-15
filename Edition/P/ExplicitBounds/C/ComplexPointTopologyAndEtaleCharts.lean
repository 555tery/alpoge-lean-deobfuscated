/- Reading edition
Constructs the topology on complex points using affine charts, proves compactness for
proper schemes by ultrafilters, and develops analytic coordinates for standard étale
algebras.
-/

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Filter.FilterProduct
import P.ExplicitBounds.A.AffineChartsAndArithmeticPoints
import P.ExplicitBounds.A.AbelianVarietyPointsAndUniformization

namespace ArithBounds.AbelianVariety2.Complex

variable {F R : Type} [Field F] [CommRing R] [Algebra F R] [Algebra F ℂ]

noncomputable scoped instance : TopologicalSpace (R →ₐ[F] ℂ) :=
  .induced (fun (w : R →ₐ[F] ℂ) (a : R) => w a) inferInstance

theorem is_embedding_alg_hom_coe : Topology.IsEmbedding fun (w : R →ₐ[F] ℂ) (a : R) => w a :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

theorem continuous_alg_hom_eval (a : R) : Continuous fun w : R →ₐ[F] ℂ => w a :=
  (continuous_apply a).comp is_embedding_alg_hom_coe.continuous

theorem tendsto_alg_hom_iff {α : Type} {l : Filter α} {w : α → R →ₐ[F] ℂ} {o : R →ₐ[F] ℂ} :
    Filter.Tendsto w l (nhds o) ↔ ∀ a, Filter.Tendsto (fun t => w t a) l (nhds (o a)) :=
  is_embedding_alg_hom_coe.tendsto_nhds_iff.trans tendsto_pi_nhds

end ArithBounds.AbelianVariety2.Complex

namespace ArithBounds.AbelianVariety2.Complex

open CategoryTheory AlgebraicGeometry MonObj Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev specOverField : Over (Spec (.of F)) := Over.mk (Affine.specMap5 (algebraMap F R))

noncomputable def specOverMap2 (φ : R →ₐ[F] S) : specOverField F S ⟶ specOverField F R :=
  Over.homMk (Affine.specMap5 φ.toRingHom) ((Affine.spec_map_comp _ _).symm.trans
    (congrArg Affine.specMap5 φ.comp_algebraMap))

theorem spec_over_map_comp (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) :
    specOverMap2 (ψ.comp φ) = specOverMap2 ψ ≫ specOverMap2 φ :=
  Over.OverMorphism.ext (Affine.spec_map_comp φ.toRingHom ψ.toRingHom)

noncomputable abbrev underlyingSchemeHom (h : specOverField F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem exists_alg_hom_factorization (θ : specOverField F R ⟶ X) {P : specOverField F S ⟶ X} {z : R →+* S}
    (h : underlyingSchemeHom P = Affine.specMap5 z ≫ underlyingSchemeHom θ) :
    ∃ w : R →ₐ[F] S, P = specOverMap2 w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : underlyingSchemeHom θ ≫ X.hom = Affine.specMap5 (algebraMap F R) := Over.w θ
  have h1 : Affine.specMap5 (z.comp (algebraMap F R)) = Affine.specMap5 (algebraMap F S) := by
    rw [Affine.spec_map_comp, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (Affine.spec_map_injective h1)⟩, Over.OverMorphism.ext h, fun _ =>
    rfl⟩

theorem exists_affine_chart_at_field_point {Ω : Type} [Field Ω] [Algebra F Ω] (P : specOverField F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : specOverField F R ⟶ X) (_ : IsOpenImmersion
      (underlyingSchemeHom θ))
      (w : R →ₐ[F] Ω), P = specOverMap2 w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := underlyingSchemeHom P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := Affine.exists_spec_map (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := Affine.factor_of_closed_point_mem2 (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := exists_alg_hom_factorization (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem local_chart_fraction_formula (θ : specOverField F R ⟶ X) [IsOpenImmersion (underlyingSchemeHom θ)]
    (h : specOverField F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : Affine.specMap5 z₀ ≫ underlyingSchemeHom h = Affine.specMap5 w₀ ≫
      underlyingSchemeHom θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, specOverMap2 z ≫ h = specOverMap2 w ≫ θ ∧ ∀ a,
        w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ :=
    Affine.exists_basic_open_neighborhood ((underlyingSchemeHom θ).isOpenEmbedding.isOpen_range.preimage
    (underlyingSchemeHom h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := Affine.basic_open_fraction_coordinates (underlyingSchemeHom θ) (underlyingSchemeHom h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [Affine.ring_hom_eq_of_chart_comp_eq _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, hCont20, h7⟩ := exists_alg_hom_factorization θ (P := specOverMap2 z ≫ h) h4
    exact ⟨u, hCont20, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (specOverField F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : specOverField F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => specOverMap2 w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem continuous_affine_point_map2 (h : specOverField F R ⟶ X) :
    Continuous fun w : R →ₐ[F] ℂ => specOverMap2 w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem continuous_of_affine_charts {Z : Type} [TopologicalSpace Z] {c : (specOverField F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : specOverField F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (specOverMap2 w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem continuous_postcomp2 (φ : X ⟶ Y) : Continuous fun P : specOverField F ℂ ⟶ X => P ≫ φ :=
  continuous_of_affine_charts fun _ _ _ h => by
    simpa only [Category.assoc] using continuous_affine_point_map2 (h ≫ φ)

theorem is_open_embedding_affine_chart (θ : specOverField F R ⟶ X) [IsOpenImmersion (underlyingSchemeHom θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => specOverMap2 w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => specOverMap2 w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (Affine.ring_hom_eq_of_chart_comp_eq (underlyingSchemeHom θ)
      (congrArg underlyingSchemeHom e))
  refine .of_continuous_injective_isOpenMap (continuous_affine_point_map2 θ) inj fun V hV S _ _ h =>
    ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := local_chart_fraction_formula θ h (congrArg underlyingSchemeHom e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (continuous_alg_hom_eval f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_alg_hom_iff.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((continuous_alg_hom_eval (g a)).tendsto z₀).div
      (((continuous_alg_hom_eval f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z hCont20 h7
  exact ⟨W z, h7, (h2 z hCont20).symm⟩

theorem mul_eq_product_map_comp [MonObj X] (θ : specOverField F R ⟶ X) (κ : specOverField F S ⟶ X)
    (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (specOverMap2 u ≫ θ) * (specOverMap2 w ≫ κ) =
      specOverMap2 (productMap u w) ≫ ((specOverMap2 includeLeft ≫ θ) *
        (specOverMap2 includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← spec_over_map_comp, ← spec_over_map_comp,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem continuous_product_map :
    Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  is_embedding_alg_hom_coe.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b =>
      exact ((continuous_alg_hom_eval a).comp continuous_fst).mul
        ((continuous_alg_hom_eval b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (specOverField F ℂ ⟶ X) where
  continuous_inv := continuous_postcomp2 _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := exists_affine_chart_at_field_point P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := exists_affine_chart_at_field_point Q
    refine (((is_open_embedding_affine_chart θ).prodMap
      (is_open_embedding_affine_chart κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((continuous_affine_point_map2 _).comp continuous_product_map).congr fun x =>
      (mul_eq_product_map_comp θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

noncomputable def germRingHom3 : (α → ℂ) →+* (Germ (𝒰 : Filter α) ℂ) := Germ.coeRingHom _

noncomputable def boundedGermValuationSubring2 : ValuationSubring (Germ (𝒰 : Filter α) ℂ) where
  carrier := {x | ∃ a C, x = germRingHom3 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
  mul_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a * b, C * D, by simp, (h.and k).mono fun j h => norm_mul_le_of_le h.1 h.2⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a + b, C + D, by simp, (h.and k).mono fun j h => norm_add_le_of_le h.1 h.2⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, C, rfl, h⟩
    exact ⟨-a, C, by simp, by simpa using h⟩
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ : ∃ a, germRingHom3 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem exists_limit_of_bounded_evaluations (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰,
    ‖W t a‖ ≤ C) :
    ∃ o, Tendsto W 𝒰 (𝓝 o) := by
  have : ∀ a, ∃ c, Tendsto (fun t => W t a) 𝒰 (𝓝 c) := fun a => by
    obtain ⟨C, hC⟩ := h a
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (𝒰.map fun t => W t a) (le_principal_iff.2 (hC.mono fun _ => mem_closedBall_zero_iff.2))
    exact ⟨c, hc⟩
  choose o ho using this
  exact ⟨{ toFun := o
           map_one' := tendsto_nhds_unique (ho 1) (by simp)
           map_mul' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).mul (ho b))
           map_zero' := tendsto_nhds_unique (ho 0) (by simp)
           map_add' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).add (ho b))
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, tendsto_alg_hom_iff.2 ho⟩

end

theorem compact_space_of_proper2 [IsProper X.hom] : CompactSpace (specOverField F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := Affine.exists_finite_affine_chart_cover2 X.hom
  let θ : ∀ j, specOverField F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (underlyingSchemeHom (θ j)) := fun j => (C j).vanishing4
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = specOverMap2 w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (underlyingSchemeHom P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := Affine.factor_of_closed_point_mem2 _ _ hj
      exact ⟨j, (exists_alg_hom_factorization (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : specOverField F ℂ ⟶ X) (h : ∃ w, P = specOverMap2 w ≫ θ j) => h
  let z := (germRingHom3 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = germRingHom3 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ :=
    Affine.extend_point_to_valuation_subring X.hom (boundedGermValuationSubring2 𝒰)
    ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (Affine.specMap5 z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← Affine.spec_map_comp]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (boundedGermValuationSubring2 𝒰)))
  obtain ⟨u, rfl⟩ := Affine.factor_of_closed_point_mem2 _ _ hk
  rw [← Category.assoc, ← Affine.spec_map_comp] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := local_chart_fraction_formula (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := exists_limit_of_bounded_evaluations 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : germRingHom3 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 hDecomp44
    rwa [v2 _ p1, ← hDecomp44, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((continuous_affine_point_map2 (θ k)).tendsto o).comp ho).congr'
    (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end ArithBounds.AbelianVariety2.Complex

namespace ArithBounds.AbelianVariety2.Complex

open Polynomial Filter Topology
variable {F S : Type} [Field F] [CommRing S] [Algebra F S] [Algebra F ℂ] {n : ℕ}

noncomputable def evalPolynomialAtPair (q : (MvPolynomial (Fin n) F)[X]) (z : (Fin n → ℂ) × ℂ) : ℂ :=
  q.eval₂ (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ) z.2

theorem analytic_at_chart_pair_eval (q : (MvPolynomial (Fin n) F)[X]) (z : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (evalPolynomialAtPair q) z := by
  unfold evalPolynomialAtPair
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (AnalyticAt.aeval_mvPolynomial (fun l =>
    ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)).analyticAt z)
    _).mul (analyticAt_snd.pow i)

theorem continuous_eval_polynomial_at_pair (q : (MvPolynomial (Fin n) F)[X]) : Continuous (evalPolynomialAtPair q) :=
  continuous_iff_continuousAt.2 fun z => (analytic_at_chart_pair_eval q z).continuousAt

theorem exists_analytic_chart_pair_inverse (q : (MvPolynomial (Fin n) F)[X]) {z : (Fin n → ℂ) × ℂ}
    (h : evalPolynomialAtPair (derivative q) z ≠ 0) :
      ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      z ∈ φ.source ∧ (∀ y, φ y = (y.1, evalPolynomialAtPair q y)) ∧ AnalyticAt ℂ φ.symm (φ z) := by
  have h1 := (analytic_at_chart_pair_eval q z).differentiableAt.hasFDerivAt
  have h2 : fderiv ℂ (evalPolynomialAtPair q) z (0, 1) = evalPolynomialAtPair (derivative q) z := by
    refine (h1.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).unique
      ?_
    simpa only [evalPolynomialAtPair, eval_map, derivative_map, Function.comp_def, id] using
      (q.map (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ)).hasDerivAt z.2
  let L := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).prod (fderiv ℂ (evalPolynomialAtPair q) z)
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun ⟨a, b⟩ e => by
    obtain ⟨rfl, e2⟩ : a = 0 ∧ fderiv ℂ (evalPolynomialAtPair q) z (a, b) = 0 := Prod.mk.inj e
    rw [show ((0 : Fin n → ℂ), b) = b • (0, 1) by simp, map_smul, h2] at e2
    simpa [h] using e2
  have h3 : ContDiffAt ℂ ⊤ (fun y => (y.1, evalPolynomialAtPair q y)) z :=
    (analyticAt_fst.prod (analytic_at_chart_pair_eval q z)).contDiffAt
  have h4 : HasFDerivAt (fun y => (y.1, evalPolynomialAtPair q y))
      ((LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv : _ →L[ℂ] _) z :=
    hasFDerivAt_fst.prodMk h1
  exact ⟨h3.toOpenPartialHomeomorph _ h4 (by simp), h3.mem_toOpenPartialHomeomorph_source h4 _,
    fun _ => rfl, (h3.to_localInverse h4 (by simp)).analyticAt⟩

variable [Algebra (MvPolynomial (Fin n) F) S] [IsScalarTower F (MvPolynomial (Fin n) F) S]

theorem exists_etale_chart_with_detection [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]
    (o : S →ₐ[F] ℂ) :
    ∃ (t : Fin n → S) (e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ)), o ∈ e.source ∧
      (∀ w l, e w l = w (t l) - o (t l)) ∧ (∀ a, AnalyticAt ℂ (fun x => e.symm x a) 0) ∧
      (IsDomain S → ∀ a, (∀ᶠ w in 𝓝 o, w a = 0) → a = 0) := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
  let t : Fin n → S := fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)
  let c : (S →ₐ[F] ℂ) → (Fin n → ℂ) × ℂ := fun w => (fun l => w (t l), w P.x)
  have cc : Continuous c :=
    (continuous_pi fun l => continuous_alg_hom_eval _).prodMk (continuous_alg_hom_eval _)
  have h0 : ∀ w : S →ₐ[F] ℂ, w.comp (IsScalarTower.toAlgHom F _ S) = MvPolynomial.aeval (c w).1 :=
    fun w => MvPolynomial.algHom_ext fun l => by simp [c, t]
  have h1 : ∀ (w : S →ₐ[F] ℂ) (q : (MvPolynomial (Fin n) F)[X]),
      w (aeval P.x q) = evalPolynomialAtPair q (c w) := fun w q => by
    rw [evalPolynomialAtPair, ← h0]
    exact hom_eval₂ q _ (w : S →+* ℂ) P.x
  have hf : ∀ w, evalPolynomialAtPair P.f (c w) = 0 := fun w => by rw [← h1, P.hasMap.1, map_zero]
  have hg : ∀ w, evalPolynomialAtPair P.g (c w) ≠ 0 := fun w => h1 w _ ▸ (P.hasMap.2.map w).ne_zero
  choose p k hp using P.exists_mul_aeval_x_g_pow_eq_aeval_x
  have h2 : ∀ (w : S →ₐ[F] ℂ) a, w a = evalPolynomialAtPair (p a) (c w) / evalPolynomialAtPair P.g (c w) ^ k a :=
    fun w a => by
    rw [eq_div_iff (pow_ne_zero _ (hg w)), ← h1, ← h1, ← hp, map_mul, map_pow]
  have h3 : ∀ z, evalPolynomialAtPair P.f z = 0 → evalPolynomialAtPair P.g z ≠ 0 → ∃ w, c w = z := fun z a b => by
    let _ := (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ).toAlgebra
    have : IsScalarTower F (MvPolynomial (Fin n) F) ℂ :=
      .of_algebraMap_eq fun a => ((MvPolynomial.aeval z.1).commutes a).symm
    let u := (P.lift z.2 ⟨a, b.isUnit⟩).comp P.equivRing.toAlgHom
    exact ⟨u.restrictScalars F, Prod.ext (funext fun l => (u.commutes _).trans
      (MvPolynomial.aeval_X _ _))
        ((congrArg (P.lift z.2 ⟨a, b.isUnit⟩) P.equivRing_x).trans (P.lift_X _ _))⟩
  have := Nonempty.intro o
  choose! m hm using h3
  obtain ⟨φ₀, f1, f2, hInverse14⟩ := exists_analytic_chart_pair_inverse P.f (z := c o)
    (h1 o _ ▸ (P.hasMap.isUnit_derivative_f.map o).ne_zero)
  obtain ⟨φ, f1, f2, hInverse14, hConstraint⟩ : ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      c o ∈ φ.source ∧ (∀ y, φ y = (y.1, evalPolynomialAtPair P.f y)) ∧ AnalyticAt ℂ φ.symm (φ (c o)) ∧
      ∀ y ∈ φ.source, evalPolynomialAtPair P.g y ≠ 0 :=
    ⟨φ₀.restrOpen _ (isOpen_ne_fun (continuous_eval_polynomial_at_pair P.g) continuous_const), ⟨f1, hg o⟩, f2, hInverse14,
      fun _ h => h.2⟩
  let j : (Fin n → ℂ) → (Fin n → ℂ) × ℂ := fun x => (x + (c o).1, 0)
  have hj3 : ∀ x, AnalyticAt ℂ j x :=
    fun x => (analyticAt_id.add analyticAt_const).prod analyticAt_const
  have powAct : Continuous j := by fun_prop
  have h4 : ∀ w, j ((c w).1 - (c o).1) = φ (c w) := fun w => by simp [j, f2, hf]
  have h5 : ∀ x, j x ∈ φ.target → c (m (φ.symm (j x))) = φ.symm (j x) := fun x hx =>
    hm _ (congrArg Prod.snd ((f2 _).symm.trans (φ.right_inv hx))) (hConstraint _ (φ.map_target hx))
  let e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ) :=
    { toFun w := (c w).1 - (c o).1
      invFun x := m (φ.symm (j x))
      source := c ⁻¹' φ.source
      target := j ⁻¹' φ.target
      map_source' w hw := by rw [Set.mem_preimage, h4]; exact φ.map_source hw
      map_target' x hx := by rw [Set.mem_preimage, h5 x hx]; exact φ.map_target hx
      left_inv' w hw := AlgHom.ext fun a => by rw [h4, φ.left_inv hw, h2, hm _ (hf w) (hg w), ← h2]
      right_inv' x hx := by
        rw [h5 x hx, sub_eq_iff_eq_add]
        exact congrArg Prod.fst ((f2 _).symm.trans (φ.right_inv hx))
      open_source := φ.open_source.preimage cc
      open_target := φ.open_target.preimage powAct
      continuousOn_toFun := (cc.fst.sub continuous_const).continuousOn
      continuousOn_invFun :=
        is_embedding_alg_hom_coe.continuousOn_iff.2 (continuousOn_pi.2 fun a => by
        have hCont20 := φ.continuousOn_symm.comp powAct.continuousOn (Set.mapsTo_preimage _ _)
        exact (((continuous_eval_polynomial_at_pair (p a)).comp_continuousOn hCont20).div
          (((continuous_eval_polynomial_at_pair P.g).comp_continuousOn hCont20).pow (k a))
          fun x hx => pow_ne_zero _ (hConstraint _ (φ.map_target hx))).congr fun x hx =>
            (h2 _ a).trans (by rw [h5 x hx]; rfl)) }
  have e0 : e o = 0 := sub_self _
  have e1 : ∀ᶠ x in 𝓝 0, x ∈ e.target := e.open_target.mem_nhds (e0 ▸ e.map_source f1)
  refine ⟨t, e, f1, fun _ _ => rfl, fun a => ?_, fun _ a ha => ?_⟩
  · have hCont20 := hInverse14.comp_of_eq (hj3 0) (by rw [← h4, sub_self])
    exact (((analytic_at_chart_pair_eval (p a) _).comp hCont20).div (((analytic_at_chart_pair_eval P.g _).comp hCont20).pow
      (k a))
      (pow_ne_zero _ (hConstraint _ (φ.map_target e1.self_of_nhds)))).congr (e1.mono fun x hx =>
        ((h2 _ a).trans (by rw [show c (e.symm x) = _ from h5 x hx]; rfl)).symm)
  · by_contra a0
    have hi : IsIntegral (MvPolynomial (Fin n) F) (aeval P.x (p a)) :=
      adjoin_le_integralClosure ⟨P.f, P.monic_f, P.hasMap.1⟩ (aeval_mem_adjoin_singleton _ _)
    obtain ⟨r, hrNeZero, b, hb⟩ := hi.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero
      (hp a ▸ mul_ne_zero a0 (P.hasMap.2.pow _).ne_zero))
    have hCont20 : evalPolynomialAtPair (C r) ∘ j = 0 := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0)
      (fun x _ => (analytic_at_chart_pair_eval _ _).comp (hj3 x)) analyticOnNhd_const (by
        filter_upwards [e1, (e0 ▸ e.tendsto_symm f1).eventually ha] with x x1 hMemT14
        have := h1 (e.symm x) (C r)
        rw [aeval_C, hb, ← hp, map_mul, map_mul, hMemT14, zero_mul, zero_mul, evalPolynomialAtPair, eval₂_C,
          sub_eq_iff_eq_add.1 (e.right_inv x1)] at this
        simpa [evalPolynomialAtPair] using this.symm)
    refine hrNeZero (MvPolynomial.map_injective _ (algebraMap F ℂ).injective
      (MvPolynomial.funext fun x => ?_))
    simpa [evalPolynomialAtPair, j, MvPolynomial.aeval_def] using congrFun hCont20 (x - (c o).1)

end ArithBounds.AbelianVariety2.Complex

namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry MonObj

structure IsAnalyticGroupChart {G : Type} [CommGroup G] [TopologicalSpace G] {g : ℕ}
    (e : OpenPartialHomeomorph G (Fin g → ℂ)) : Prop where
  mem : 1 ∈ e.source
  zero : e 1 = 0
  law : AnalyticAt ℂ (fun x : (Fin g → ℂ) × (Fin g → ℂ) => e (e.symm x.1 * e.symm x.2)) 0

end ArithBounds.AbelianVariety2

namespace ArithBounds.AbelianVariety2.Complex

open CategoryTheory AlgebraicGeometry Filter Topology Limits

theorem power_range_mem_nhds_one {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    {g : ℕ}
    {e : OpenPartialHomeomorph G (Fin g → ℂ)} (h : IsAnalyticGroupChart e) {N : ℕ} (hN : N ≠ 0) :
    Set.range (fun x : G => x ^ N) ∈ 𝓝 1 := by
  have s0 : e.symm 0 = 1 := by rw [← h.zero, e.left_inv h.mem]
  have e1 : ∀ᶠ x in 𝓝 0, e (e.symm x) = x := h.zero ▸ e.eventually_right_inverse' h.mem
  have e2 : ∀ n : ℕ, ∀ᶠ x in 𝓝 0, e.symm (e (e.symm x ^ n)) = e.symm x ^ n := fun n => by
    have := ((h.zero ▸ e.tendsto_symm h.mem).pow n)
    rw [one_pow] at this
    exact this.eventually (e.eventually_left_inverse h.mem)
  obtain ⟨L, h1⟩ : ∃ L : _ →L[ℂ] _, HasStrictFDerivAt _ L _ := ⟨_, h.law.hasStrictFDerivAt⟩
  have l1 := (HasFDerivAt.comp (f := fun x => (x, 0)) (0 : Fin g → ℂ) h1.hasFDerivAt
    (hasFDerivAt_prodMk_left 0 0)).unique
    ((hasFDerivAt_id 0).congr_of_eventuallyEq (e1.mono fun x hx => by simpa [s0] using hx))
  have routing_lower_bound := (h1.hasFDerivAt.comp (0 : Fin g → ℂ) (hasFDerivAt_prodMk_right 0 0)).unique
    ((hasFDerivAt_id 0).congr_of_eventuallyEq (e1.mono fun x hx => by simpa [s0] using hx))
  have routing_index_count_le_two_pow_T : ∀ a b, L (a, b) = a + b := fun a b => by
    rw [show (a, b) = (a, 0) + (0, b) by simp, map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun l1 a) (DFunLike.congr_fun routing_lower_bound b)
  have h2 : ∀ n : ℕ, HasStrictFDerivAt (fun x => e (e.symm x ^ n))
      ((n : ℂ) • ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0 := fun n => by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_smul]
      exact hasStrictFDerivAt_const _ _
    | succ n ih =>
      have h3 : (0 : (Fin g → ℂ) × (Fin g → ℂ)) = (e (e.symm 0 ^ n), id 0) := by
        rw [s0, one_pow, h.zero]; rfl
      rw [h3] at h1
      refine ((HasStrictFDerivAt.comp (f := fun x => (e (e.symm x ^ n), id x)) 0 h1
        (ih.prodMk (hasStrictFDerivAt_id 0))).congr_of_eventuallyEq
        ((e2 n).mono fun x hx => by simp only [hx, id, pow_succ])).congr_fderiv ?_
      ext1 a
      simp [routing_index_count_le_two_pow_T, add_smul]
  have h4 := (h2 N).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun a =>
    ⟨(N : ℂ)⁻¹ • a, by simp [smul_smul, hN]⟩)
  simp only [s0, one_pow] at h4
  rw [← e.symm_map_nhds_eq h.mem, ← h4, map_map]
  exact (e2 N).mono fun x hx => ⟨_, hx.symm⟩

theorem exists_complex_point_lift2 {X Y : Scheme.{0}} (φ : X ⟶ Y) [LocallyOfFiniteType φ]
    [Surjective φ]
    (P : Spec (.of ℂ) ⟶ Y) : ∃ Q : Spec (.of ℂ) ⟶ X, Q ≫ φ = P := by
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd φ P)
  obtain ⟨y, -⟩ := (pullback.snd φ P).surjective (IsLocalRing.closedPoint ℂ)
  obtain ⟨x, -, hx : IsClosed {x}⟩ :=
    nonempty_inter_closedPoints ⟨y, Set.mem_univ y⟩ isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint (pullback.snd φ P) x hx ≫ pullback.fst φ P, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]⟩

end ArithBounds.AbelianVariety2.Complex
