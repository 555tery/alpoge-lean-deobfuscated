/- Reading edition
Defines projective coordinate charts, multihomogeneous laws and theta parametrizations,
proves coordinate uniqueness and descent, and shows that finite products preserve the
theta conditions.
-/

import Mathlib.Analysis.Calculus.FDeriv.Mul
import P.ExplicitBounds.A.AbelianVarietyPointsAndUniformization

section
open ArithBounds.AbelianVariety2
namespace ArithBounds.ThetaAlgebraization

open CategoryTheory AlgebraicGeometry MvPolynomial Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def hasLocalProjectiveLifts {J : Type} {ι : J → Type} (U : Set E) (g : ∀ j, E → ι j → ℂ) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U, (∀ j, ∃ c : ℂ, g j u' = c • g j u) →
    ∀ N ∈ 𝓝 u, ∀ᶠ w in 𝓝 u', ∃ w' ∈ N, ∀ j, ∃ c : ℂ, g j w = c • g j w'

end

def hasMultihomogeneousLaws {A Ω α J κ : Type} [CommRing A] [Field Ω] {ι : J → Type} (e : A →+* Ω)
    (x : α → ∀ j, ι j → Ω) (y : α → κ → Ω) : Prop :=
  ∀ a₀, ∃ (p : κ → MvPolynomial (Σ j, ι j) A) (d : J →₀ ℕ),
    (∀ k, IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) (p k) d) ∧
    (fun k => eval₂ e (fun s => x a₀ s.1 s.2) (p k)) ≠ 0 ∧
    ∀ a, ∃ c : Ω, (fun k => eval₂ e (fun s => x a s.1 s.2) (p k)) = c • y a

variable {K : Type} [Field K]

structure ProjectiveCoordinateCover (X : Over (Spec (.of K))) (ι : Type) where
  U : ι → X.left.Opens
  t : ∀ j, ι → Γ(X.left, U j)
  hSegment : ∀ j, IsAffineOpen (U j)
  cover : ⨆ j, U j = ⊤
  one : ∀ j, t j j = 1
  inf : ∀ i j, U j ⊓ U i = X.left.basicOpen (t j i)
  mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ U i →
    ⊤ ≤ P ⁻¹ᵁ U j → evalSection2 P (U j) (t j k) = evalSection2 P (U j) (t j i) * evalSection2 P
      (U i) (t i k)
  gen : ∀ j (s : Γ(X.left, U j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : specOver3 e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ U j →
      evalSection2 P.left (U j) s = eval₂ e (fun i => evalSection2 P.left (U j) (t j i)) p

def ProjectiveCoordinateCover.HasProjectiveCoords {X : Over (Spec (.of K))} {ι : Type} (c : ProjectiveCoordinateCover X ι)
    {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.U j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * evalSection2 P (c.U j) (c.t j i)

def meetsEveryLocallyClosed {T : Scheme} {Ω : Type} [Field Ω] (S : Set (Spec (.of Ω) ⟶ T)) : Prop :=
  ∀ C V : Set T, IsClosed C → IsOpen V → (C ∩ V).Nonempty → ∃ P ∈ S, Set.range P ⊆ C ∩ V

end ArithBounds.ThetaAlgebraization

end

section
open ArithBounds.AbelianVariety2
namespace ArithBounds.ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {U : Y.Opens}
    {P Q : Spec (.of R) ⟶ Y}

noncomputable def sectionValueHom (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem sectionValue_eq_hom (h : ⊤ ≤ P ⁻¹ᵁ U) (s) : evalSection2 P U s = sectionValueHom h s :=
  dite_eq_left h

theorem eval_section_comp_spec_map (h : ⊤ ≤ P ⁻¹ᵁ U) (w : R →+* S) :
    ⊤ ≤ (specMap3 w ≫ P) ⁻¹ᵁ U ∧ ∀ s,
      evalSection2 (specMap3 w ≫ P) U s = w (evalSection2 P U s) := by
  have h' : ⊤ ≤ (specMap3 w ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (specMap3 w x))
  refine ⟨h', fun s => ?_⟩
  rw [evalSection2, evalSection2, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (specMap3 w) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE U ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem spec_sectionValueHom_fromSpec (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    specMap3 (sectionValueHom h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem eq_of_sectionValues_eq (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, evalSection2 P U s = evalSection2 Q U s) : P = Q := by
  rw [← spec_sectionValueHom_fromSpec hU h, ← spec_sectionValueHom_fromSpec hU h',
    show sectionValueHom h = sectionValueHom h' from RingHom.ext fun s => by
    rw [← sectionValue_eq_hom, ← sectionValue_eq_hom, e]]

theorem eval_section_from_spec (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (specMap3 φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s,
      evalSection2 (specMap3 φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (specMap3 φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (spec_sectionValueHom_fromSpec hU h))
  rw [sectionValue_eq_hom h]
  exact congrArg (fun f => f.hom s) this

theorem maps_into_basicOpen_iff_isUnit (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (evalSection2 P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, evalSection2, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

end

variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : ProjectiveCoordinateCover X ι)

theorem ProjectiveCoordinateCover.exists_projective_coords_of_local_ring {R : Type} [CommRing R] [IsLocalRing R]
    (P : Spec (.of R) ⟶ X.left) :
    ∃ x, c.HasProjectiveCoords P x := by
  have : P (IsLocalRing.closedPoint R) ∈ ⨆ j, c.U j := by rw [c.cover]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  have h := (Scheme.preimage_eq_top_of_closedPoint_mem P hj).ge
  have e : evalSection2 P (c.U j) (c.t j j) = 1 := by rw [c.one, sectionValue_eq_hom h, map_one]
  exact ⟨fun i => evalSection2 P (c.U j) (c.t j i), j, h, by simp [e], fun i => by simp [e]⟩

theorem ProjectiveCoordinateCover.HasProjectiveCoords.chart_iff_is_unit_and_coords_eq {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left} {x : ι →
    R}
    (h : c.HasProjectiveCoords P x) (j : ι) : (⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j)) ∧
      (IsUnit (x j) → ∀ i, x i = x j * evalSection2 P (c.U j) (c.t j i)) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have e : ⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j) := by
    rw [h3 j, IsUnit.mul_iff, and_iff_right h2, ← maps_into_basicOpen_iff_isUnit h1, ← c.inf,
      Scheme.Hom.preimage_inf, le_inf_iff,
      and_iff_right h1]
  refine ⟨e, fun u i => ?_⟩
  rw [h3 i, h3 j, c.mul R P j k i (e.2 u) h1, mul_assoc]

theorem ProjectiveCoordinateCover.HasProjectiveCoords.coordinates_iff_unit_smul {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left}
    {x y : ι → R}
    (h : c.HasProjectiveCoords P x) : c.HasProjectiveCoords P y ↔ ∃ a : Rˣ, y = a • x := by
  constructor
  · rintro ⟨j, h1, ⟨b, hb⟩, h3⟩
    obtain ⟨hEval65, hApplied8⟩ := h.chart_iff_is_unit_and_coords_eq c j
    obtain ⟨a, ha⟩ := hEval65.1 h1
    refine ⟨b * a⁻¹, funext fun i => ?_⟩
    rw [h3 i, Pi.smul_apply, hApplied8 ⟨a, ha⟩ i, ← ha, ← hb, Units.smul_def, smul_eq_mul, Units.val_mul,
      mul_assoc, Units.inv_mul_cancel_left]
  · rintro ⟨a, rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := h
    refine ⟨j, h1, a.isUnit.mul h2, fun i => ?_⟩
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    rw [h3 i, mul_assoc]

theorem ProjectiveCoordinateCover.HasProjectiveCoords.map {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R')
    {P : Spec (.of R) ⟶ X.left} {x : ι → R} (h : c.HasProjectiveCoords P x) :
    c.HasProjectiveCoords (specMap3 ψ ≫ P) fun i => ψ (x i) := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨hEval65, hApplied8⟩ := eval_section_comp_spec_map h1 ψ
  exact ⟨j, hEval65, h2.map ψ, fun i => by rw [hApplied8, ← map_mul, ← h3]⟩

theorem ProjectiveCoordinateCover.HasProjectiveCoords.ext {R : Type} [CommRing R] {e : K →+* R}
    {P Q : specOver3 e ⟶ X} {x : ι → R}
    (h : c.HasProjectiveCoords P.left x) (k : c.HasProjectiveCoords Q.left x) : P = Q := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨hEval65, hApplied8⟩ := k.chart_iff_is_unit_and_coords_eq c j
  refine Over.OverMorphism.ext (eq_of_sectionValues_eq (c.hSegment j) h1 (hEval65.2 h2) fun s => ?_)
  obtain ⟨p, hp⟩ := c.gen j s
  rw [hp R e P h1, hp R e Q (hEval65.2 h2)]
  exact congrArg (eval₂ e · p) (funext fun i => h2.mul_left_cancel ((h3 i).symm.trans (hApplied8 h2 i)))

theorem ProjectiveCoordinateCover.HasProjectiveCoords.descend4 {F Ω : Type} [Field F] [Field Ω] (e : K →+* F)
    (ψ : F →+* Ω)
    {P : specOver3 (ψ.comp e) ⟶ X} {x : ι → F} (h : c.HasProjectiveCoords P.left fun i => ψ (x i)) :
    ∃ Q : specOver3 e ⟶ X, c.HasProjectiveCoords Q.left x ∧ specMap3 ψ ≫ Q.left = P.left := by
  obtain ⟨j, h1, h2, h3⟩ := h
  have e1 : ∀ s, ∃ y, ψ y = sectionValueHom h1 s := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine ⟨eval₂ e (fun i => x i / x j) p, ?_⟩
    rw [← sectionValue_eq_hom, hp Ω _ P h1, eval₂_comp_left]
    refine congrArg (eval₂ _ · p) (funext fun i => ?_)
    rw [Function.comp_apply, map_div₀, div_eq_iff h2.ne_zero, mul_comm]
    exact h3 i
  choose f hf using e1
  let φ : Γ(X.left, c.U j) →+* F :=
    { toFun := f
      map_one' := ψ.injective (by simp [hf])
      map_mul' a b := ψ.injective (by simp [hf])
      map_zero' := ψ.injective (by simp [hf])
      map_add' a b := ψ.injective (by simp [hf]) }
  obtain ⟨hEval65, hApplied8⟩ := eval_section_from_spec (c.hSegment j) φ
  have e2 : specMap3 ψ ≫ specMap3 φ ≫ (c.hSegment j).fromSpec = P.left := by
    rw [← spec_sectionValueHom_fromSpec (c.hSegment j) h1,
      show sectionValueHom h1 = ψ.comp φ from RingHom.ext fun s => (hf s).symm,
      ← Category.assoc]
    exact congrArg (· ≫ _) (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)).symm
  refine ⟨Over.homMk (specMap3 φ ≫ (c.hSegment j).fromSpec) ?_, ⟨j, hEval65, ?_, fun i => ψ.injective ?_⟩,
    e2⟩
  · obtain ⟨g, hg⟩ := Spec.map_surjective ((specMap3 φ ≫ (c.hSegment j).fromSpec) ≫ X.hom)
    have e3 : Spec.map (g ≫ CommRingCat.ofHom ψ) = specMap3 (ψ.comp e) := by
      rw [Spec.map_comp, hg, ← Category.assoc]
      exact (congrArg (· ≫ X.hom) e2).trans (Over.w P)
    have hEstimate12 : g = CommRingCat.ofHom e := CommRingCat.hom_ext (RingHom.ext fun a =>
      ψ.injective (congrArg (fun f => f.hom a) (Spec.map_injective e3)))
    exact hg.symm.trans (congrArg Spec.map hEstimate12)
  · exact Ne.isUnit fun m => h2.ne_zero (by simp [m])
  · refine (h3 i).trans ?_
    rw [map_mul, sectionValue_eq_hom h1, ← hf]
    exact congrArg (fun a => ψ (x j) * ψ a) (hApplied8 _).symm

theorem geometric_points_meet_locally_closed {Ω : Type} [Field Ω] [IsAlgClosed Ω] (e : K →+* Ω)
    (T : Over (Spec (.of K)))
    [LocallyOfFiniteType T.hom] : meetsEveryLocallyClosed (Set.range fun P : specOver3 e ⟶ T => P.left) := by
  intro C V hC hV h
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  obtain ⟨x, h1, hx⟩ := nonempty_inter_closedPoints h (hC.isLocallyClosed.inter hV.isLocallyClosed)
  have : IsFinite (T.left.fromSpecResidueField x ≫ T.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.1 hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  obtain ⟨g, hg⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
  have i : g.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hg]
    infer_instance
  let _ := g.hom.toAlgebra
  let _ := e.toAlgebra
  have : Algebra.IsIntegral K (T.left.residueField x) := ⟨i⟩
  let l : T.left.residueField x →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨_, ⟨Over.homMk (specMap3 l.toRingHom ≫ T.left.fromSpecResidueField x) ?_, rfl⟩, ?_⟩
  · rw [Category.assoc, ← hg]
    exact (Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext l.commutes)))
  · rintro _ ⟨y, rfl⟩
    change T.left.fromSpecResidueField x (specMap3 l.toRingHom y) ∈ _
    rwa [Scheme.fromSpecResidueField_apply]

end ArithBounds.ThetaAlgebraization

end

namespace ArithBounds.ThetaAlgebraization

open CategoryTheory Matrix MvPolynomial

structure IsIrreducibleProjectiveImage {k G ι : Type} [Field k] (x : G → ι → k) : Prop where
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : k), x a = c • x b → a = b
  closed : ∀ y : ι → k, y ≠ 0 → (∀ p : MvPolynomial ι k,
    (∀ a (c : k), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : k), y = c • x a
  exists_torsion_mul_eval_ne_zero : ∀ p q : MvPolynomial ι k, (∀ a (c : k), eval (c • x a) (p * q) = 0) →
    (∀ a (c : k), eval (c • x a) p = 0) ∨ ∀ a (c : k), eval (c • x a) q = 0

structure ThetaParametrization {k E ι : Type} [Field k] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (e : k →+* ℂ) (Λ : AddSubgroup E) (X : E → ι → ℂ) : Prop where
  diff : Differentiable ℂ X
  ne : ∀ z, X z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, X z = c • X w) ↔ z - w ∈ Λ
  vanishing4 : ∀ z t (c : ℂ), fderiv ℂ X z t = c • X z → t = 0
  exists_compact : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → k), X z = c • fun i => e (y i)

def hasSubtractionLaws {A k G ι : Type} [CommRing A] [Field k] [AddCommGroup G] (e : A →+* k)
    (x : G → ι → k) :
    Prop := hasMultihomogeneousLaws e (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j)) fun a =>
      x (a.1 - a.2)

end ArithBounds.ThetaAlgebraization

section
open ArithBounds.AbelianVariety2 ArithBounds.Embedding6
namespace ArithBounds.ThetaAlgebraization

open CategoryTheory AlgebraicGeometry MvPolynomial Topology
variable {K : Type} [Field K]

structure GaloisProjectiveImage (k : AlgebraicIntermediateField) {G ι : Type} [MulAction (absoluteFixingGroup k) G]
    (x : G → ι → RationalAlgebraicClosure) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : RationalAlgebraicClosure), x a = c • x b → a = b
  smul : ∀ (g : absoluteFixingGroup k) a, ∃ c : RationalAlgebraicClosure, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → RationalAlgebraicClosure, y ≠ 0 → (∀ p : MvPolynomial ι RationalAlgebraicClosure,
    (∀ a (c : RationalAlgebraicClosure), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : RationalAlgebraicClosure),
      y = c • x a
  exists_torsion_mul_eval_ne_zero : ∀ p q : MvPolynomial ι RationalAlgebraicClosure, (∀ a (c : RationalAlgebraicClosure), eval (c • x a) (p * q) = 0) →
    (∀ a (c : RationalAlgebraicClosure), eval (c • x a) p = 0) ∨ ∀ a (c : RationalAlgebraicClosure), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure ProjectiveLatticeUniformization (e : RationalAlgebraicClosure →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι]
    (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  vanishing4 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  exists_compact : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → RationalAlgebraicClosure), f z = c • fun i => e (y i)

def isThetaConjugation {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure ThetaUniformization2 (e : RationalAlgebraicClosure →+* ℂ) {k : AlgebraicIntermediateField} (A : AbelianVariety4 k) {ι : Type}
    (c : ProjectiveCoordinateCover A.X ι)
    (Λ : AddSubgroup E) (f : E → ι →
      ℂ) (u : E →+ Points2 A (e.comp (algebraMap k RationalAlgebraicClosure))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.HasProjectiveCoords (u z).toSchemeHom (f z)

end ArithBounds.ThetaAlgebraization

end

section
open ArithBounds.Embedding6
namespace ArithBounds.ThetaAlgebraization

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E']
  {e : RationalAlgebraicClosure →+* ℂ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    {Λ : AddSubgroup E}
  {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ} {K : AlgebraicIntermediateField}

omit [Fintype ι] in
private theorem prod_update_eq_mul_prod_erase2 (a : J → ι → ℂ) (x : J → ι) (j : J) (i : ι) :
    ∏ k, a k (Function.update x j i k) = a j i * ∏ k ∈ Finset.univ.erase j, a k (x k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [Fintype ι] in
theorem tensor_proportional_iff {a b : J → ι → ℂ} (ha : ∀ j, a j ≠ 0) :
    (∃ c : ℂ, (fun x : J → ι => ∏ j, a j (x j)) = c • fun x : J → ι => ∏ j, b j (x j)) ↔
      ∀ j, ∃ c : ℂ, a j = c • b j := by
  constructor
  · rintro ⟨c, hc⟩ j
    choose x hx using fun j => Function.ne_iff.1 (ha j)
    have A : ∏ k ∈ Finset.univ.erase j, a k (x k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx k
    refine ⟨c * (∏ k ∈ Finset.univ.erase j, b k (x k)) / ∏ k ∈ Finset.univ.erase j, a k (x k),
      funext fun i => ?_⟩
    have := congrFun hc (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul, prod_update_eq_mul_prod_erase2] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff A, this]
    ring
  · intro h
    choose c hc using h
    exact ⟨∏ j, c j, funext fun x => by simp [hc, Finset.prod_mul_distrib]⟩

private theorem differentiable_finset_prod2 {α : Type} (s : Finset α) {g : α → E →
    ℂ} (h : ∀ a, Differentiable ℂ (g a)) :
    Differentiable ℂ fun z => ∏ a ∈ s, g a z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp only [Finset.prod_cons]; exact (h a).mul ih

theorem theta_finite_product (h : ProjectiveLatticeUniformization e Λ f) :
    ProjectiveLatticeUniformization e (AddSubgroup.pi Set.univ fun _ : J => Λ)
    fun (z : J → E) (x : J → ι) => ∏ j, f (z j) (x j) := by
  have d : ∀ j i, Differentiable ℂ fun z : J → E => f (z j) i := fun j i =>
    (differentiable_pi.1 h.diff i).comp (differentiable_apply j)
  have hSplitBound : Differentiable ℂ fun (z : J → E) (x : J → ι) => ∏ j, f (z j) (x j) :=
    differentiable_pi.2 fun x => differentiable_finset_prod2 _ fun j => d j _
  refine ⟨hSplitBound, fun z => ?_, fun z w => ?_, fun z t c k => ?_, ?_, fun z n hn hz => ?_⟩
  · choose x hx using fun j => Function.ne_iff.1 (h.ne (z j))
    exact Function.ne_iff.2 ⟨x, Finset.prod_ne_zero_iff.2 fun k _ => hx k⟩
  · rw [tensor_proportional_iff fun j => h.ne (z j)]
    simp [h.inj, AddSubgroup.mem_pi]
  · funext j
    choose x hx using fun j => Function.ne_iff.1 (h.ne (z j))
    have A : ∏ k ∈ Finset.univ.erase j, f (z k) (x k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have hHAux7 := (differentiable_finset_prod2 (Finset.univ.erase j) (fun k =>
      d k (x k)) z).hasFDerivAt
    generalize fderiv ℂ (fun z : J → E => ∏ k ∈ Finset.univ.erase j, f (z k) (x k)) z = H at hHAux7
    refine h.vanishing4 (z j) (t j) (c - H t / ∏ k ∈ Finset.univ.erase j, f (z k) (x k)) (funext fun i =>
      ?_)
    have a := hasFDerivAt_pi'.1 (hSplitBound z).hasFDerivAt (Function.update x j i)
    have b := ((hasFDerivAt_pi'.1 (h.diff (z j)).hasFDerivAt i).comp z
      (hasFDerivAt_apply (𝕜 := ℂ) j z)).fun_mul hHAux7
    simp only [prod_update_eq_mul_prod_erase2] at a
    have hEval65 := DFunLike.congr_fun (a.unique b) t
    have hApplied8 := congrFun k (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul, prod_update_eq_mul_prod_erase2] at hApplied8
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hApplied8,
      add_apply, smul_apply, smul_eq_mul,
      Function.comp_apply] at hEval65
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -hEval65
  · obtain ⟨C, c1, c2⟩ := h.exists_compact
    refine ⟨Set.pi Set.univ fun _ => C, isCompact_univ_pi fun _ => c1, fun z => ?_⟩
    choose w hWidthBound hNotMemRange using fun j => c2 (z j)
    exact ⟨w, fun j _ => hWidthBound j, fun j _ => hNotMemRange j⟩
  · choose c y hy using fun j => h.alg (z j) n hn (hz j trivial)
    exact ⟨∏ j, c j, fun x => ∏ j, y j (x j), funext fun x => by
      simp [hy, Finset.prod_mul_distrib]⟩

end ArithBounds.ThetaAlgebraization

end
