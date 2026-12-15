/- Reading edition
Develops affine chart factorizations and valuation extensions for proper schemes, then
defines abelian varieties, their geometric points, inertia actions and normalized complex
uniformizations.
-/

import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder

namespace ArithBounds.AbelianVariety2.Affine

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev specMap5 (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem spec_map_comp (f : R →+* S) (g : S →+* T) :
    specMap5 (g.comp f) = specMap5 g ≫ specMap5 f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem spec_map_injective {f g : R →+* S} (h : specMap5 f = specMap5 g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem exists_spec_map (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = specMap5 f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem ring_hom_eq_of_chart_comp_eq {w w' : R →+* S}
    (h : specMap5 w ≫ ι = specMap5 w' ≫ ι) : w = w' :=
  spec_map_injective ((cancel_mono ι).1 h)

theorem factor_through_affine_open (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = specMap5 w ≫ ι := by
  obtain ⟨w, hw⟩ := exists_spec_map (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem factor_of_closed_point_mem2 [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = specMap5 w ≫ ι := by
  refine factor_through_affine_open ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem basic_open_fraction_coordinates (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, specMap5 z ≫ h = specMap5 w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ :=
    factor_through_affine_open ι (specMap5 (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [spec_map_comp, Category.assoc, ← hρ, ← Category.assoc, ← spec_map_comp,
      IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem exists_basic_open_of_surjection {μ : S →+* T} (hμ : Function.Surjective μ)
    {V : Set (PrimeSpectrum S)}
    (hV : IsOpen V) (h : ∀ q, PrimeSpectrum.comap μ q ∈ V) :
    ∃ f, μ f = 1 ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hV.isClosed_compl
  have h1 : I.map μ = ⊤ := by
    by_contra h1
    obtain ⟨q, h2, h3⟩ := Ideal.exists_le_maximal _ h1
    exact (hI.ge (Ideal.map_le_iff_le_comap.1 h3) : PrimeSpectrum.comap μ ⟨q, h2.isPrime⟩ ∈ Vᶜ)
      (h _)
  obtain ⟨f, h2, h3⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).1 ((Ideal.eq_top_iff_one _).1 h1)
  exact ⟨f, h3, fun q hq => by_contra fun h4 => hq (hI.le h4 h2)⟩

theorem exists_basic_open_neighborhood {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure FiniteTypeAffineChart {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [vanishing4 : IsOpenImmersion ι]
  comp : ι ≫ s = specMap5 (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] FiniteTypeAffineChart.ring FiniteTypeAffineChart.alg FiniteTypeAffineChart.vanishing4

theorem exists_finite_affine_chart_cover2 {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → FiniteTypeAffineChart s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : FiniteTypeAffineChart s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := exists_spec_map (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (specMap5 a) := ha ▸ inferInstance
    let _ := a.toAlgebra
    have h2 : Algebra.FiniteType M R :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
    obtain ⟨t, ht⟩ := h2.out
    refine ⟨⟨R, ι, ha, t.card, fun i => t.equivFin.symm i, ?_⟩, hy⟩
    rw [← ht]
    congr 1
    ext z
    exact ⟨fun ⟨i, e⟩ => e ▸ (t.equivFin.symm i).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩
  choose C hC using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => Set.range (C y).ι)
    (fun y => (C y).ι.isOpenEmbedding.isOpen_range) fun y _ => Set.mem_iUnion.2 ⟨y, hC y⟩
  refine ⟨t, inferInstance, fun j => C j, fun y => ?_⟩
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨⟨j, hj⟩, h⟩

theorem extend_point_to_valuation_subring {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M))
    [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = specMap5 (O.subtype.comp a)) :
      ∃ Q : Spec (.of O) ⟶ X, P = specMap5 O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, specMap5 a, ⟨h.trans (spec_map_comp _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end ArithBounds.AbelianVariety2.Affine

namespace ArithBounds.IsArithmeticSubgroup

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def pointwiseFixingSubgroup2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev AlgebraicClosureRat := AlgebraicClosure ℚ

abbrev AlgebraicIntermediateField2 := IntermediateField ℚ AlgebraicClosureRat

noncomputable abbrev absoluteFixingGroup2 (k : AlgebraicIntermediateField2) := pointwiseFixingSubgroup2 (k : Set AlgebraicClosureRat)

def IsResiduePowerAction2 {p : ℕ} [Fact p.Prime] (e : AlgebraicClosureRat →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgebraicClosureRat) :
    Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure AbelianVariety5 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AbelianVariety5.grp AbelianVariety5.proper AbelianVariety5.integral

section RingMaps
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMap4 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev specOver4 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMap4 i)

noncomputable def specOverMap3 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    specOver4 i' ⟶ specOver4 i :=
  Over.homMk (specMap4 ψ) (by
    simp only [Over.mk_hom, specMap4, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end RingMaps

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : AbelianVariety5 F) : IsCommMonObj A.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def Points4 (A : AbelianVariety5 F) (i : F →+* R) : Type := Additive (specOver4 i ⟶ A.X)

open MonObj in
noncomputable instance (A : AbelianVariety5 F) (i : F →+* R) : AddCommGroup (Points4 A i) :=
  inferInstanceAs (AddCommGroup (Additive (specOver4 i ⟶ A.X)))

def Points4.toOverHom {A : AbelianVariety5 F} {i : F →+* R} (P : Points4 A i) :
    specOver4 i ⟶ A.X := Additive.toMul P

noncomputable def Points4.toSchemeHom {A : AbelianVariety5 F} {i : F →+* R}
    (P : Points4 A i) : Spec (.of R) ⟶ A.X.left :=
  P.toOverHom.left

theorem Points4.ext {A : AbelianVariety5 F} {i : F →+* R} {P Q : Points4 A i}
    (h : P.toSchemeHom = Q.toSchemeHom) : P = Q :=
  Over.OverMorphism.ext (f := P.toOverHom) (g := Q.toOverHom) h

noncomputable def Points4.mapPoints (A : AbelianVariety5 F) {i : F →+* R} {i' : F →+* R'}
    (ψ : R →+* R')
    (h : ψ.comp i = i') : Points4 A i →+ Points4 A i' where
  toFun P := Additive.ofMul (specOverMap3 ψ h ≫ P.toOverHom)
  map_zero' := MonObj.comp_one (specOverMap3 ψ h)
  map_add' P Q := MonObj.comp_mul (specOverMap3 ψ h) P.toOverHom Q.toOverHom

noncomputable def dimension6 (A : AbelianVariety5 F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : AlgebraicIntermediateField2}

abbrev GeometricPoints2 (A : AbelianVariety5 K) : Type := Points4 A (algebraMap K AlgebraicClosureRat)

theorem fixing_aut_comp_algebra_map (g : absoluteFixingGroup2 K) :
    (g.1 : AlgebraicClosureRat →+* AlgebraicClosureRat).comp (algebraMap K AlgebraicClosureRat) = algebraMap K AlgebraicClosureRat :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : AbelianVariety5 K) :
    DistribMulAction (absoluteFixingGroup2 K) (GeometricPoints2 A) where
  smul g P := Points4.mapPoints A (g.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) (fixing_aut_comp_algebra_map g) P
  one_smul P := by
    apply Points4.ext
    show specMap4 (RingHom.id AlgebraicClosureRat) ≫ P.toSchemeHom = _
    simp [specMap4]
  mul_smul g h P := by
    apply Points4.ext
    show specMap4 ((g.1 : AlgebraicClosureRat →+* AlgebraicClosureRat).comp (h.1 : AlgebraicClosureRat →+* AlgebraicClosureRat)) ≫ P.toSchemeHom =
      specMap4 (g.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) ≫ specMap4 (h.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) ≫ P.toSchemeHom
    simp [specMap4]
  smul_zero g := map_zero (Points4.mapPoints A _ (fixing_aut_comp_algebra_map g))
  smul_add g := map_add (Points4.mapPoints A _ (fixing_aut_comp_algebra_map g))

abbrev Place4 (K : AlgebraicIntermediateField2) := HeightOneSpectrum (𝓞 K)

structure PadicEmbeddingAtPlace (w : Place4 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : AlgebraicClosureRat →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosureRat)‖ < 1

attribute [instance] PadicEmbeddingAtPlace.prime

def dividesInteger (w : Place4 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def IsInertiaElement (w : Place4 K) (g : absoluteFixingGroup2 K) : Prop :=
  ∃ E : PadicEmbeddingAtPlace w, IsResiduePowerAction2 E.e 1 g.1

def FixesPrimeToPlaceTorsion (A : AbelianVariety5 K) (w : Place4 K) (g : absoluteFixingGroup2 K) : Prop :=
  ∀ (n : ℕ) (P : GeometricPoints2 A), ¬ dividesInteger w n → n • P = 0 → g • P = P

def InertiaFixesTorsion2 (A : AbelianVariety5 K) (w : Place4 K) : Prop :=
  ∀ g, IsInertiaElement w g → FixesPrimeToPlaceTorsion A w g

open Classical in
noncomputable def evalSection {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IsNormalizedUniformization2 {F : AlgebraicIntermediateField2} {X : AbelianVariety5 F} {σ : F →+* ℂ} {I : Type}
    [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ Points4 X σ) : Prop where
  surj : Function.Surjective u
  hTranslate6 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => evalSection (u z).toSchemeHom V s) {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).toSchemeHom ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => evalSection (u z).toSchemeHom U (t i)) (ContinuousLinearMap.id ℂ (I →
    ℂ)) 0

end ArithBounds.IsArithmeticSubgroup
