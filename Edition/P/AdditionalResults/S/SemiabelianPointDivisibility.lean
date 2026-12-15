/- Reading edition
Combines surjectivity of the projection onto the abelian quotient with coordinatewise
roots of torus elements to establish divisibility of semiabelian points.
-/

import P.AdditionalResults.G.GenericSubgroupsAndAbelianRoots
import P.AdditionalResults.S.SemiabelianExtensionFunctorConstruction

namespace AbelianSetting2.AbelianGroupModel.SemiabelianCosetBoundTransfer

open CategoryTheory AlgebraicGeometry MonObj ArithmeticResults.LogCotangent2 AbelianVariety2 ExtensionModelFromAbelianCharts

theorem projection_surjective {K : Ground2} (G : AbelianGroupModel K) :
    Function.Surjective (projectToBase G Algebraic2) := by
  intro P
  obtain ⟨s, hs, h⟩ := nonempty_lift_int P
  obtain ⟨f, hFrameEstimate, hf⟩ : ∃ f ∈ s, f ≠ 0 := by
    by_contra hNonzero
    push Not at hNonzero
    rw [Ideal.span_eq_bot.2 hNonzero] at hs
    exact bot_ne_top hs
  obtain ⟨Q, hQ⟩ := h f hFrameEstimate
  have hle : Submonoid.powers f ≤ IsUnit.submonoid Algebraic2 :=
    (Submonoid.powers_le (P := IsUnit.submonoid Algebraic2)).2 (IsUnit.mk0 f hf)
  let e : Algebraic2 ≃ₐ[Algebraic2] Localization.Away f := IsLocalization.atUnits _ _ hle
  let g : Localization.Away f →ₐ[K] Algebraic2 := (e.symm : Localization.Away f →ₐ[Algebraic2] Algebraic2).restrictScalars K
  have hg : g.comp (IsScalarTower.toAlgHom K Algebraic2 (Localization.Away f)) = AlgHom.id K Algebraic2 := by
    ext x
    change e.symm (algebraMap Algebraic2 (Localization.Away f) x) = x
    exact e.symm.commutes x
  refine ⟨specOverMap4 g ≫ Q, ?_⟩
  change (specOverMap4 g ≫ Q) ≫ G.proj.hom.hom = P
  have auxiliaryBlockCompatibility := spec_over_comp (IsScalarTower.toAlgHom K Algebraic2 (Localization.Away f)) g
  rw [hg, spec_over_id] at auxiliaryBlockCompatibility
  rw [Category.assoc, hQ, ← Category.assoc]
  exact (congrArg (· ≫ P) auxiliaryBlockCompatibility).symm.trans (Category.id_comp P)

theorem exists_torus_pow_eq {t m : ℕ} (hm : m ≠ 0) (u : Fin t → Algebraic2ˣ) : ∃ v, v ^ m = u := by
  have key (a : Algebraic2ˣ) : ∃ b : Algebraic2ˣ, b ^ m = a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : Algebraic2) (Nat.pos_of_ne_zero hm)
    have hZNeZero : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm] at hz
      exact a.ne_zero hz.symm
    exact ⟨Units.mk0 z hZNeZero, Units.ext (by simpa using hz)⟩
  choose b hb using key
  exact ⟨fun j => b (u j), funext fun j => by simpa using hb (u j)⟩

theorem exists_semiabelian_pow_eq (abelian_charts_exist : AbelianChartsExist) (projModel : ProjectiveGroupModel) (presentation : OrdinaryCotangentRealization)
    (closed_locus_and_inclusion_properties : ClosedLocusAndInclusionProperties) (closed_subgroup_structure : ClosedSubgroupFiniteIndexModel) (K : Ground2) [NumberField K] (G : AbelianGroupModel K)
    (m : ℕ) (hm : m ≠ 0) (P : G.RationalPoint2) : ∃ Q, Q ^ m = P := by
  obtain ⟨x, hx⟩ := exists_abelian_variety_pow_eq abelian_charts_exist projModel presentation closed_locus_and_inclusion_properties closed_subgroup_structure K G.base m hm
    (projectToBase G Algebraic2 P)
  obtain ⟨P₀, rfl⟩ := projection_surjective G x
  obtain ⟨u, hu⟩ := (G.exact (algebraMap K Algebraic2) (P * (P₀ ^ m)⁻¹)).1 (by
    change projectToBase G Algebraic2 (P * (P₀ ^ m)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, hx, mul_inv_cancel])
  obtain ⟨v, rfl⟩ := exists_torus_pow_eq hm u
  refine ⟨P₀ * G.torusElement _ v, ?_⟩
  rw [mul_pow, ← map_pow, hu, mul_comm, inv_mul_cancel_right]

end AbelianSetting2.AbelianGroupModel.SemiabelianCosetBoundTransfer
