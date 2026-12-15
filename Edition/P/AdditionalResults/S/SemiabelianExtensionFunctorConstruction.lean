/- Reading edition
Constructs the semiabelian point functor over its abelian base, proves local lifting after
localization, and obtains an extension model from abelian charts.
-/

import P.AdditionalResults.S.SemiabelianPresentationTransferCriteria
import P.AdditionalResults.A.AbelianProjectiveGroupFunctor
import P.AdditionalResults.A.AbelianHeightBoundsOffInfiniteCosets

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial ArithmeticResults.LogCotangent2 AbelianVariety2

noncomputable section

variable {K : Ground2} (G : AbelianGroupModel K)

instance instIsCommMonObj : IsCommMonObj G.X := G.comm

namespace ExtensionModelFromAbelianCharts

abbrev CoordinateFamily (R : Type) [CommRing R] [Algebra K R] : Type := Over.mk (specMap2 (algebraMap K R)) ⟶ G.X

variable {G} {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def pointsMapOfAlgHom (f : R →ₐ[K] S) : CoordinateFamily G R →* CoordinateFamily G S where
  toFun P := specOverMap4 f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

variable (G) in
def projectToBase (R : Type) [CommRing R] [Algebra K R] : CoordinateFamily G R →* G.base.RationalPoint2 (algebraMap K R) where
  toFun P := P ≫ G.proj.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' P Q := MonObj.mul_comp _ _ _

theorem nonempty_lift_int (P : G.base.RationalPoint2 (algebraMap K R)) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ Q : CoordinateFamily G (Localization.Away f),
      Q ≫ G.proj.hom.hom = specOverMap4 (IsScalarTower.toAlgHom K R (Localization.Away f)) ≫ P := by
  classical
  choose U sec hxU hSection using G.exists_local_section
  choose I hI using fun x => exists_ideal_preimage_top_iff P.left (U x)
  refine ⟨⋃ x, (I x : Set R), ?_, fun f hf => ?_⟩
  · by_contra hNonzero
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNonzero
    letI : Field (R ⧸ M) := Ideal.Quotient.field M
    have : Subsingleton (Spec (.of (R ⧸ M))) := inferInstanceAs (Subsingleton (PrimeSpectrum (R ⧸ M)))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of (R ⧸ M))) := inferInstanceAs (Nonempty (PrimeSpectrum (R ⧸ M)))
    have htop : ⊤ ≤ (specMap2 (Ideal.Quotient.mk M) ≫ P.left) ⁻¹ᵁ U ((specMap2 (Ideal.Quotient.mk M) ≫ P.left) x₀) := by
      intro y _
      rw [Subsingleton.elim y x₀]
      exact hxU _
    have h1 := (hI _ (R ⧸ M) (Ideal.Quotient.mk M)).1 htop
    have h2 : (I ((specMap2 (Ideal.Quotient.mk M) ≫ P.left) x₀) : Set R) ⊆ M := fun a ha =>
      hle (Ideal.subset_span (Set.mem_iUnion.2 ⟨_, ha⟩))
    have h3 := Ideal.map_mono (f := Ideal.Quotient.mk M) h2
    rw [Ideal.map_quotient_self, h1] at h3
    exact top_ne_bot (le_bot_iff.1 h3)
  · obtain ⟨x, hfx⟩ := Set.mem_iUnion.1 hf
    have htop : ⊤ ≤ (specMap2 (algebraMap R (Localization.Away f)) ≫ P.left) ⁻¹ᵁ U x :=
      (hI x _ (algebraMap R (Localization.Away f))).2 (Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem _ hfx) (IsLocalization.Away.algebraMap_isUnit f))
    have hrange : Set.range (specMap2 (algebraMap R (Localization.Away f)) ≫ P.left) ⊆ Set.range (U x).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact htop trivial
    have hgs : IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x ≫ G.proj.hom.hom.left =
        specMap2 (algebraMap R (Localization.Away f)) ≫ P.left := by
      rw [hSection, IsOpenImmersion.lift_fac]
    refine ⟨Over.homMk (IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x) ?_, ?_⟩
    · simp only [Over.mk_hom]
      rw [← Over.w G.proj.hom.hom, Category.assoc, reassoc_of% hgs, Over.w P]
      simp only [Over.mk_hom, specMap2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    · apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, specOverMap4, Category.assoc, IsScalarTower.coe_toAlgHom]
      exact hgs

variable {r n : ℕ} (c : G.base.importedCharts (r + 1)) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
  (hWitness : ∀ i k, c.chartEvalHom3 k (ρ i) = 0)
  (hk : ∀ k q, c.chartEvalHom3 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
    (∀ i, aeval x (ρ i) = 0) → aeval x q = 0)

variable (G) in
def toGroupFunctor : TorusExtension (projectiveGroupFunctorOfCharts c ρ hWitness hk) G.t where
  CoordinateFamily R _ _ := Additive (CoordinateFamily G R)
  group R _ _ := inferInstance
  map f := (pointsMapOfAlgHom f).toAdditive
  map_id P := by
    change specOverMap4 (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [spec_over_id, Category.id_comp]
  map_map f f' P := by
    change specOverMap4 f' ≫ specOverMap4 f ≫ Additive.toMul P = specOverMap4 (f'.comp f) ≫ Additive.toMul P
    rw [spec_over_comp, Category.assoc]
  proj := (projectToBase G _).toAdditive
  proj_map f P := by
    change (specOverMap4 f ≫ Additive.toMul P) ≫ G.proj.hom.hom = specOverMap4 f ≫ Additive.toMul P ≫ G.proj.hom.hom
    rw [Category.assoc]
  torusElement := (G.torusElement _).toAdditive
  torusElementMap {R S} _ _ _ _ f u := by
    change specOverMap4 f ≫ G.torusElement _ u = G.torusElement _ fun j => Units.map (f : R →* S) (u j)
    have h := G.baseChange6 (algebraMap K R) (f : R →+* S) u
    have key : ∀ i : K →+* S, i = algebraMap K S → ∀ v, (G.torusElement i v).left = (G.torusElement (algebraMap K S) v).left := by
      rintro _ rfl _
      rfl
    rw [key _ (AlgHom.comp_algebraMap f)] at h
    apply Over.OverMorphism.ext
    simp only [specOverMap4, Over.comp_left, Over.homMk_left]
    exact h.symm
  torusElementInjective {R} _ _ _ _ h := G.torusElementInjective (algebraMap K R) h
  exact {R} _ _ P := (G.exact (algebraMap K R) (Additive.toMul P)).trans
    ⟨fun ⟨u, hu⟩ => ⟨.ofMul u, hu⟩, fun ⟨u, hu⟩ => ⟨u.toMul, hu⟩⟩
  lift P := by
    obtain ⟨s, hs, h⟩ := nonempty_lift_int (Additive.toMul P)
    exact ⟨s, hs, fun f hf => (h f hf).imp fun Q hQ => hQ⟩

end ExtensionModelFromAbelianCharts

open ExtensionModelFromAbelianCharts in
theorem extension_model_of_abelian_charts : ExtensionModelFromAbelianCharts := by
  intro abelian_charts_exist K _ G
  obtain ⟨m, ⟨c⟩⟩ := abelian_charts_exist K G.base
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (AbelianSetting2.AbelianHeightBoundTransfer.ne_zero_of_ne_zero c)
  obtain ⟨n, ρ, hh, hWitness, hk⟩ := exists_dual_of_linearIndependent c
  exact ⟨r, n, ρ, projectiveGroupFunctorOfCharts c ρ hWitness hk, toGroupFunctor G c ρ hWitness hk, fun R _ _ => AddEquiv.refl _, hh,
    fun _ => trivial, fun R S _ _ _ _ f P => rfl⟩

end

end AbelianSetting2.AbelianGroupModel
