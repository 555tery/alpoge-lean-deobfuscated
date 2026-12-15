/- Reading edition
Constructs the algebra of complex smooth functions on open sets, defines directional
derivations and Jacobians, and proves the chain rule and identity principle.
-/

module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Sets.Opens

@[expose] public section

noncomputable section

namespace ArithmeticCore.HeightUnderFieldExtension

open scoped ContDiff
open TopologicalSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def holomorphicAlgebra (U : Opens (ι → ℂ)) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ F : (ι → ℂ) → ℂ, ContDiffOn ℂ ∞ F U ∧ ∀ x : U, f x = F x}
  mul_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x * F' x, hF.mul hF', fun x => by simp [h, h']⟩
  add_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x + F' x, hF.add hF', fun x => by simp [h, h']⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiffOn_const, fun _ => rfl⟩

variable {U : Opens (ι → ℂ)} {V : Opens (κ → ℂ)}

def holomorphicAlgebra.ofContDiffOn (F : (ι → ℂ) → ℂ) (hF : ContDiffOn ℂ ∞ F U) : holomorphicAlgebra U :=
  ⟨fun x => F x, F, hF, fun _ => rfl⟩

def holomorphicAlgebra.extend2 (f : holomorphicAlgebra U) : (ι → ℂ) → ℂ := Function.extend Subtype.val f.1 0

@[simp]
theorem holomorphicAlgebra.extend_apply2 (f : holomorphicAlgebra U) (x : U) : holomorphicAlgebra.extend2 f x = f.1 x :=
  Subtype.val_injective.extend_apply _ _ x

theorem holomorphicAlgebra.cont_diff_on_extend (f : holomorphicAlgebra U) : ContDiffOn ℂ ∞ (holomorphicAlgebra.extend2 f) U := by
  obtain ⟨F, hF, h⟩ := f.2
  exact hF.congr fun x hx => (holomorphicAlgebra.extend_apply2 f ⟨x, hx⟩).trans (h ⟨x, hx⟩)

theorem holomorphicAlgebra.differentiable_at_extend (f : holomorphicAlgebra U) {x : ι → ℂ} (hx : x ∈ U) :
    DifferentiableAt ℂ (holomorphicAlgebra.extend2 f) x :=
  ((holomorphicAlgebra.cont_diff_on_extend f).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem holomorphicAlgebra.continuous_coe2 (f : holomorphicAlgebra U) : Continuous f.1 := by
  have h := (holomorphicAlgebra.cont_diff_on_extend f).continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at h
  convert h using 1
  funext x
  simp

theorem holomorphicAlgebra.fderiv_extend_eq (f : holomorphicAlgebra U) {F : (ι → ℂ) → ℂ} (h : ∀ x : U, f.1 x = F x) (x : U) :
    fderiv ℂ (holomorphicAlgebra.extend2 f) x = fderiv ℂ F x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (holomorphicAlgebra.extend_apply2 f ⟨y, hy⟩).trans (h ⟨y, hy⟩)

theorem holomorphicAlgebra.cont_diff_on_directional_derivative (f : holomorphicAlgebra U) (v : ι → ℂ) :
    ContDiffOn ℂ ∞ (fun x => fderiv ℂ (holomorphicAlgebra.extend2 f) x v) U := by
  exact ((holomorphicAlgebra.cont_diff_on_extend f).fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const

def holomorphicAlgebra.directionalDerivation3 (U : Opens (ι → ℂ)) (v : ι → ℂ) : Derivation ℂ (holomorphicAlgebra U) (holomorphicAlgebra U) where
  toFun f := holomorphicAlgebra.ofContDiffOn _ (holomorphicAlgebra.cont_diff_on_directional_derivative f v)
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (holomorphicAlgebra.extend2 (f + g)) x v =
      fderiv ℂ (holomorphicAlgebra.extend2 f) x v + fderiv ℂ (holomorphicAlgebra.extend2 g) x v
    rw [holomorphicAlgebra.fderiv_extend_eq (f + g) (F := holomorphicAlgebra.extend2 f + holomorphicAlgebra.extend2 g)
      (fun y => by simp) x, ((holomorphicAlgebra.differentiable_at_extend f x.2).hasFDerivAt.add
      (holomorphicAlgebra.differentiable_at_extend g x.2).hasFDerivAt).fderiv]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (holomorphicAlgebra.extend2 (c • f)) x v = c * fderiv ℂ (holomorphicAlgebra.extend2 f) x v
    rw [holomorphicAlgebra.fderiv_extend_eq (c • f) (F := fun y => c * holomorphicAlgebra.extend2 f y) (fun y => by simp) x,
      ((holomorphicAlgebra.differentiable_at_extend f x.2).hasFDerivAt.const_mul c).fderiv]
    rfl
  map_one_eq_zero' := Subtype.ext <| funext fun x => show fderiv ℂ (holomorphicAlgebra.extend2 1) x v = 0 by
    rw [holomorphicAlgebra.fderiv_extend_eq 1 (F := fun _ => 1) (fun y => rfl) x, (hasFDerivAt_const (1 : ℂ) _).fderiv]
    rfl
  leibniz' f g := Subtype.ext <| funext fun x => show fderiv ℂ (holomorphicAlgebra.extend2 (f * g)) x v =
      f.1 x * fderiv ℂ (holomorphicAlgebra.extend2 g) x v + g.1 x * fderiv ℂ (holomorphicAlgebra.extend2 f) x v by
    rw [holomorphicAlgebra.fderiv_extend_eq (f * g) (F := holomorphicAlgebra.extend2 f * holomorphicAlgebra.extend2 g)
      (fun y => by simp) x, ((holomorphicAlgebra.differentiable_at_extend f x.2).hasFDerivAt.mul
      (holomorphicAlgebra.differentiable_at_extend g x.2).hasFDerivAt).fderiv]
    simp

theorem holomorphicAlgebra.directional_derivation_apply2 (v : ι → ℂ) (f : holomorphicAlgebra U) (x : U) :
    (holomorphicAlgebra.directionalDerivation3 U v f).1 x = fderiv ℂ (holomorphicAlgebra.extend2 f) x v := rfl

theorem holomorphicAlgebra.directional_derivation_eq_line_deriv (v : ι → ℂ) (f : holomorphicAlgebra U) {F : (ι → ℂ) → ℂ}
    (h : ∀ x : U, f.1 x = F x) (x : U) {d : ℂ} (hd : HasDerivAt (fun t : ℂ => F (x.1 + t • v)) d 0) :
    (holomorphicAlgebra.directionalDerivation3 U v f).1 x = d := by
  rw [holomorphicAlgebra.directional_derivation_apply2, holomorphicAlgebra.fderiv_extend_eq f h]
  have hF : DifferentiableAt ℂ F x := by
    refine (holomorphicAlgebra.differentiable_at_extend f x.2).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (h ⟨y, hy⟩).symm.trans (holomorphicAlgebra.extend_apply2 f ⟨y, hy⟩).symm
  have hl : HasDerivAt (fun t : ℂ => x.1 + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x.1
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x.1 + (0 : ℂ) • v) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).unique hd

def holomorphicAlgebra.value2 (x : U) : holomorphicAlgebra U →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : U => ℂ) x).comp (holomorphicAlgebra U).val

def holomorphicAlgebra.comap7 (Φ : (ι → ℂ) → κ → ℂ) (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U V) :
    holomorphicAlgebra V →ₐ[ℂ] holomorphicAlgebra U where
  toFun f := ⟨fun x => f.1 ⟨Φ x, hm x.2⟩, fun x => holomorphicAlgebra.extend2 f (Φ x),
    (holomorphicAlgebra.cont_diff_on_extend f).comp hΦ hm, fun x => (holomorphicAlgebra.extend_apply2 f ⟨Φ x, hm x.2⟩).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def holomorphicAlgebra.jacobianDet6 [DecidableEq ι] (f : ι → holomorphicAlgebra U) : holomorphicAlgebra U :=
  (Matrix.of fun s t : ι => holomorphicAlgebra.directionalDerivation3 U (Pi.single t 1) (f s)).det

theorem holomorphicAlgebra.jacobian_det_apply [DecidableEq ι] (f : ι → holomorphicAlgebra U) (x : U) :
    (holomorphicAlgebra.jacobianDet6 f).1 x =
      (Matrix.of fun s t : ι => fderiv ℂ (holomorphicAlgebra.extend2 (f s)) x (Pi.single t 1)).det :=
  AlgHom.map_det (holomorphicAlgebra.value2 x) (Matrix.of fun s t : ι => holomorphicAlgebra.directionalDerivation3 U (Pi.single t 1) (f s))

theorem holomorphicAlgebra.jacobian_det_pullback [DecidableEq ι] {U' : Opens (ι → ℂ)} (Φ : (ι → ℂ) → ι → ℂ)
    (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U U') (f : ι → holomorphicAlgebra U') (x : U) :
    (holomorphicAlgebra.jacobianDet6 fun s => holomorphicAlgebra.comap7 Φ hΦ hm (f s)).1 x =
      (holomorphicAlgebra.jacobianDet6 f).1 ⟨Φ x, hm x.2⟩ * LinearMap.det (fderiv ℂ Φ x : (ι → ℂ) →ₗ[ℂ] ι → ℂ) := by
  set L : (ι → ℂ) →ₗ[ℂ] ι → ℂ :=
    LinearMap.pi fun s => (fderiv ℂ (holomorphicAlgebra.extend2 (f s)) (Φ x) : (ι → ℂ) →ₗ[ℂ] ℂ) with hL
  have hDiffAt : DifferentiableAt ℂ Φ x :=
    (hΦ.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hA : (Matrix.of fun s t : ι => fderiv ℂ (holomorphicAlgebra.extend2 (f s)) (Φ x) (Pi.single t 1)) =
      LinearMap.toMatrix' L := by
    ext s t
    simp [LinearMap.toMatrix'_apply, L]
  rw [holomorphicAlgebra.jacobian_det_apply, holomorphicAlgebra.jacobian_det_apply, ← LinearMap.det_toMatrix', hA, ← Matrix.det_mul,
    ← LinearMap.toMatrix'_comp]
  congr 1
  ext s t
  have hPullbackEq : ∀ y : U, (holomorphicAlgebra.comap7 Φ hΦ hm (f s)).1 y = (holomorphicAlgebra.extend2 (f s) ∘ Φ) y :=
    fun y => (holomorphicAlgebra.extend_apply2 (f s) ⟨Φ y, hm y.2⟩).symm
  rw [Matrix.of_apply, holomorphicAlgebra.fderiv_extend_eq _ hPullbackEq x,
    fderiv_comp (x : ι → ℂ) (holomorphicAlgebra.differentiable_at_extend (f s) (hm x.2)) hDiffAt]
  simp [LinearMap.toMatrix'_apply, L]

theorem holomorphicAlgebra.eq_zero_of_eventually_zero (hU : Convex ℝ (U : Set (ι → ℂ))) (f : holomorphicAlgebra U) (x : U)
    (h : ∀ᶠ y in nhds x, f.1 y = 0) : f = 0 := by
  apply Subtype.ext
  funext y
  change f.1 y = 0
  set ℓ : ℂ → ι → ℂ := fun t => x.1 + t • (y.1 - x.1) with hℓ
  have hLCont : Continuous ℓ := by fun_prop
  set S : Set ℂ := ℓ ⁻¹' U with hS
  have hSo : IsOpen S := U.isOpen.preimage hLCont
  have hSc : Convex ℝ S := by
    intro a ha b hb θ μ hθ hμ hSumOne
    have hThetaAddMu : (θ : ℂ) + μ = 1 := by exact_mod_cast hSumOne
    have key : ℓ (θ • a + μ • b) = θ • ℓ a + μ • ℓ b := by
      funext i
      simp only [hℓ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (x.1 i) * hThetaAddMu.symm
    change ℓ (θ • a + μ • b) ∈ (U : Set (ι → ℂ))
    rw [key]
    exact hU ha hb hθ hμ hSumOne
  have h0 : (0 : ℂ) ∈ S := by simp [hS, hℓ]
  have h1 : (1 : ℂ) ∈ S := by simp [hS, hℓ]
  have hd : DifferentiableOn ℂ (fun t => holomorphicAlgebra.extend2 f (ℓ t)) S := fun t ht =>
    ((holomorphicAlgebra.differentiable_at_extend f ht).comp t (by fun_prop : DifferentiableAt ℂ ℓ t)).differentiableWithinAt
  have hx : ∀ᶠ z in nhds x.1, holomorphicAlgebra.extend2 f z = 0 := by
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h
    filter_upwards [h, U.isOpen.mem_nhds x.2] with z hz hzMem
    rw [show z = (⟨z, hzMem⟩ : U).1 from rfl, holomorphicAlgebra.extend_apply2]
    exact hz _ rfl
  have ht : Filter.Tendsto ℓ (nhds 0) (nhds x.1) := by
    simpa [hℓ] using hLCont.tendsto 0
  have hz := (hd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0
    (ht.eventually hx) h1
  simpa [hℓ] using hz

theorem holomorphicAlgebra.is_domain_of_convex_of_nonempty (hU : Convex ℝ (U : Set (ι → ℂ))) (hNonzero : (U : Set (ι → ℂ)).Nonempty) :
    IsDomain (holomorphicAlgebra U) := by
  obtain ⟨x₀, hx₀⟩ := hNonzero
  have : Nontrivial (holomorphicAlgebra U) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : holomorphicAlgebra U => f.1 ⟨x₀, hx₀⟩) h
    simp at this⟩⟩
  have : NoZeroDivisors (holomorphicAlgebra U) := ⟨fun {f g} hfg => by
    by_contra hc
    obtain ⟨x, hx⟩ : ∃ x : U, f.1 x ≠ 0 := by
      by_contra hf
      exact hc (Or.inl (Subtype.ext (funext fun y => not_not.1 fun hy => hf ⟨y, hy⟩)))
    refine hc (Or.inr ?_)
    refine (holomorphicAlgebra.eq_zero_of_eventually_zero hU g x ?_)
    filter_upwards [(holomorphicAlgebra.continuous_coe2 f).continuousAt.eventually_ne hx] with y hy
    have : f.1 y * g.1 y = 0 := congrArg (fun k : holomorphicAlgebra U => k.1 y) hfg
    exact (mul_eq_zero.1 this).resolve_left hy⟩
  exact NoZeroDivisors.to_isDomain _

end ArithmeticCore.HeightUnderFieldExtension
