/- Reading edition
Relates Laurent orders of regular functions to integral closures, embeds rational
functions into Laurent series, and combines genus zero and residue data to prove the stage
bounds proposition.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2


namespace stage_bounds_of_genus_zero
open MilnorWood2.Field Polynomial IntermediateField Module
open scoped LaurentSeries

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem order_map_algebra_map_eq_zero (j : K →ₐ[F] F⸨X⸩) (c : F) : (j (algebraMap F K c)).order = 0 := by
  rw [AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.order_C

theorem riemann_roch_genus_unique {g₁ g₂ : ℕ} (h₁ : HasRiemannRochGenus F K g₁) (h₂ : HasRiemannRochGenus F K g₂) : g₁ = g₂ := by
  obtain ⟨φ, hφ⟩ := h₁.1
  obtain ⟨m, hm₁, hm₂⟩ := ((h₁.2 φ hφ).2.2.and (h₂.2 φ hφ).2.2).exists
  omega

theorem transcendental_of_order_neg {g : ℕ} (hK : HasRiemannRochGenus F K g) (j : K →ₐ[F] F⸨X⸩) {u : K}
    (hu : (j u).order < 0) : Transcendental F u := by
  refine (hK.2 u ?_).1
  rintro ⟨c, rfl⟩
  rw [order_map_algebra_map_eq_zero] at hu
  exact lt_irrefl _ hu

theorem mem_closure_of_regular_away [PerfectField F] (hO : DedekindOverringProperties) (hS : IntegralClosureChartProperties)
    (hK : IsOneVariableFunctionField F K) (j : K →ₐ[F] F⸨X⸩) {u : K} (hut : Transcendental F u)
    (hu : (j u).order < 0) {f : K} (hf : IsRegularAwayFromCenter j f) : f ∈ integralClosureAdjoin F u := by
  obtain ⟨hcov, hW, -⟩ := hS F K hK u hut
  refine (hO K (integralClosureAdjoin F u).toSubring hcov.1.isDedekind hcov.1.fraction).1 _ le_rfl f ?_
  intro W hW'
  have hOver : Over F W := fun c => hW' (Subalgebra.algebraMap_mem _ c)
  exact hf W hOver ⟨u, (hW W hOver).1 hW', hu⟩

theorem genus_zero_and_regular_off_equiv_polynomial [PerfectField F] (b : CurveArithmeticPrerequisites) (hGProperty2 : GenusZeroGeneratorCriterion) (hF3 : IsFunctionField2 F K)
    {g : ℕ} (hg : HasRiemannRochGenus F K g) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {u : K}
    (hu : F⟮u⟯ = ⊤) (ho : (j u).order < 0) : HasRiemannRochGenus F K 0 ∧
      ∃ e : F[X] ≃ₐ[F] regularOff2 j, ∀ p, (e p : F⸨X⸩) = j (aeval u p) := by
  have ht := transcendental_of_order_neg hg j ho
  obtain ⟨h0, hClosed4⟩ := (hGProperty2 F K).1 u ht hu
  have hoff : IsRegularAwayFromCenter j u := (((hGProperty2 F K).2 j h0 hj).2 u hu ho).1
  refine ⟨h0, ?_⟩
  let a : regularOff2 j := ⟨j u, Algebra.subset_adjoin ⟨u, hoff, rfl⟩⟩
  have hVal2 : ∀ p, ((aeval a p : regularOff2 j) : F⸨X⸩) = j (aeval u p) := fun p => by
    rw [aeval_subalgebra_coe, aeval_algHom_apply]
  have hinj : Function.Injective (aeval a : F[X] →ₐ[F] regularOff2 j) := by
    intro p q hpq
    have h1 := congrArg Subtype.val hpq
    rw [hVal2, hVal2] at h1
    exact (transcendental_iff_injective.mp ht) (j.toRingHom.injective h1)
  have hsurj : Function.Surjective (aeval a : F[X] →ₐ[F] regularOff2 j) := by
    have hle : regularOff2 j ≤ (aeval (j u)).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf' : f ∈ Algebra.adjoin F {u} :=
        hClosed4 ▸ mem_closure_of_regular_away b.hNormalize4 b.hGeneratorData2 hF3.1 j ht ho hf
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hf'
      obtain ⟨p, rfl⟩ := hf'
      exact ⟨p, aeval_algHom_apply j u p⟩
    intro c
    obtain ⟨p, hp⟩ := hle c.2
    exact ⟨p, Subtype.ext ((hVal2 p).trans ((aeval_algHom_apply j u p).symm.trans hp))⟩
  exact ⟨AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun p => hVal2 p⟩

end

theorem vanishing_polynomial_separable_degree {F : Type} [Field F] [PerfectField F] (hPBound2 : DivisorIdealExists) (P : Pair F)
    (j : P.C.field →ₐ[F] F⸨X⸩) (hj : IsExpansion2 P.x j) (u : P.C.field)
    (e : F[X] ≃ₐ[F] regularOff2 j) (he : ∀ p, (e p : F⸨X⸩) = j (aeval u p)) (f : F[X])
    (hf : ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt2 y (aeval u p)) :
    f.Separable ∧ f.natDegree = P.degree3 := by
  obtain ⟨-, I, hI, hI0, hMemRadical, hdeg⟩ := hPBound2 F P j hj
  have hSpan : Ideal.span {f} = I.comap e := by
    ext p
    rw [Ideal.mem_span_singleton, hf, Ideal.mem_comap, hI (aeval u p) (e p) (he p).symm]
  have hMapEq12 : I = (Ideal.span {f}).map e := by
    rw [hSpan, Ideal.map_comap_of_surjective _ e.surjective]
  have hfNe : f ≠ 0 := by
    rintro rfl
    apply hI0
    rw [hMapEq12, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
  have hIndexJ : (Ideal.span {f}).IsRadical := hSpan ▸ hMemRadical.comap e
  have hRadical4 : IsRadical f := fun n y hy => Ideal.mem_span_singleton.mp
    (hIndexJ (Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_span_singleton.mpr hy⟩))
  refine ⟨PerfectField.separable_iff_squarefree.mpr
    ((isRadical_iff_squarefree_of_ne_zero hfNe).mp hRadical4), ?_⟩
  rw [← finrank_quotient_span_eq_natDegree, ← hdeg]
  exact (Ideal.quotientEquivAlg _ I e hMapEq12).toLinearEquiv.finrank_eq

section
open scoped RatFunc

def ratFuncToLaurentSeries (F : Type) [Field F] : RatFunc F →ₐ[F] F⸨X⸩ where
  toRingHom := algebraMap (RatFunc F) F⸨X⸩
  commutes' c := by
    change algebraMap (RatFunc F) F⸨X⸩ (algebraMap F (RatFunc F) c) = algebraMap F F⸨X⸩ c
    rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) F⸨X⸩, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply]
    simp

theorem rat_func_to_laurent_series_X (F : Type) [Field F] : ratFuncToLaurentSeries F RatFunc.X = HahnSeries.single 1 1 := by
  change algebraMap (RatFunc F) F⸨X⸩ RatFunc.X = _
  exact RatFunc.coe_X

end

theorem adjoin_inv_X_eq_top (F : Type) [Field F] : F⟮(RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self F (RatFunc.X : RatFunc F)⁻¹)

theorem adjoin_inv_symm_X_eq_top {F L : Type} [Field F] [Field L] [Algebra F L] (e : L ≃ₐ[F] RatFunc F) :
    F⟮e.symm (RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : e z ∈ F⟮(RatFunc.X : RatFunc F)⁻¹⟯ := (adjoin_inv_X_eq_top F) ▸ trivial
  have hm := (IntermediateField.mem_map (f := (e.symm : RatFunc F →ₐ[F] L)) _).mpr
    ⟨e z, hz, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
  simpa using hm

end stage_bounds_of_genus_zero

theorem stage_bounds_of_genus_zero : StageBoundsOfGenusZeroAndResidues := by
  intro b hGProperty2 _ hPBound2 hBControl F _ _
  refine ⟨fun P => ?_, fun f hfm hFrameEstimate => ?_⟩
  · obtain ⟨hF3, -, hgen, -⟩ := b.words' F P.C
    obtain ⟨j, hj⟩ := (b.hSectionAux3 F P.C).1 P.x
    have key : ∀ u f, P.IsPolynomial2 u f →
        HasRiemannRochGenus F P.C.field 0 ∧ f.Separable ∧ f.natDegree = P.degree3 := by
      rintro u f ⟨hu, huSpec, -, hf⟩
      have ho : (j u).order < 0 := lt_of_not_ge fun h => huSpec ((hj.2 u).1 h)
      obtain ⟨h0, e, he⟩ := stage_bounds_of_genus_zero.genus_zero_and_regular_off_equiv_polynomial b hGProperty2 hF3 hgen j hj.1 hu ho
      exact ⟨h0, stage_bounds_of_genus_zero.vanishing_polynomial_separable_degree hPBound2 P j hj u e he f hf⟩
    refine ⟨⟨fun hg => ?_, fun ⟨u, f, h⟩ => stage_bounds_of_genus_zero.riemann_roch_genus_unique hgen (key u f h).1⟩,
      fun u f h => (key u f h).2⟩
    rw [hg] at hgen
    obtain ⟨⟨u, hu, ho⟩, -⟩ := (hGProperty2 F P.C.field).2 j hgen hj.1
    obtain ⟨-, e, he⟩ := stage_bounds_of_genus_zero.genus_zero_and_regular_off_equiv_polynomial b hGProperty2 hF3 hgen j hj.1 hu ho
    obtain ⟨-, I, hI, hI0, -, -⟩ := hPBound2 F P j hj
    let J : Ideal (Polynomial F) := I.comap e
    have hJNonneg : J ≠ ⊥ := by
      obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
      intro h
      have hm : e.symm a ∈ J := by simpa [J, Ideal.mem_comap] using haI
      rw [h, Ideal.mem_bot] at hm
      exact ha0 (by simpa using congrArg e hm)
    classical
    let g := Submodule.IsPrincipal.generator J
    have hgStep : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hg0 : g ≠ 0 := fun h => hJNonneg (by rw [← hgStep, h, Ideal.span_singleton_eq_bot.mpr rfl])
    refine ⟨u, normalize g, hu, fun h => not_le.mpr ho ((hj.2 u).2 h),
      Polynomial.monic_normalize hg0, fun p => ?_⟩
    rw [normalize_dvd_iff, ← Ideal.mem_span_singleton, hgStep, Ideal.mem_comap]
    exact hI (Polynomial.aeval u p) (e p) (he p).symm
  · have hXAux6 : Transcendental F (RatFunc.X : RatFunc F) := RatFunc.transcendental_X
    obtain ⟨h0K, -⟩ := (hGProperty2 F (RatFunc F)).1 RatFunc.X hXAux6 RatFunc.adjoin_X
    have hRatFunc : IsFunctionField2 F (RatFunc F) := (((b.hArithmeticData2 F (RatFunc F)).1 0).mp h0K).1
    obtain ⟨C, ⟨e⟩⟩ := b.hModelInput6 F (RatFunc F) hRatFunc
    obtain ⟨hF3, -, hgen, -⟩ := b.words' F C
    let j : C.field →ₐ[F] LaurentSeries F := (stage_bounds_of_genus_zero.ratFuncToLaurentSeries F).comp e.toAlgHom
    have hjAux4 : j (e.symm RatFunc.X) = HahnSeries.single 1 1 := by
      simp [j, stage_bounds_of_genus_zero.rat_func_to_laurent_series_X]
    have hj1 : ∃ t, (j t).order = 1 :=
      ⟨e.symm RatFunc.X, by rw [hjAux4]; exact HahnSeries.order_single one_ne_zero⟩
    obtain ⟨x, hx⟩ := (b.hSectionAux3 F C).2.1 j hj1
    set u : C.field := e.symm (RatFunc.X⁻¹) with huDef
    have hmul : j u * j (e.symm RatFunc.X) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, map_one, map_one]
    have hMapUNe : j u ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
    have ho : (j u).order < 0 := by
      have h1 := congrArg HahnSeries.order hmul
      rw [HahnSeries.order_mul hMapUNe (by rw [hjAux4]; exact HahnSeries.single_ne_zero one_ne_zero),
        HahnSeries.order_one, hjAux4, HahnSeries.order_single one_ne_zero] at h1
      omega
    have hu : IntermediateField.adjoin F {u} = ⊤ := stage_bounds_of_genus_zero.adjoin_inv_symm_X_eq_top e
    obtain ⟨-, ψ, hψ⟩ := stage_bounds_of_genus_zero.genus_zero_and_regular_off_equiv_polynomial b hGProperty2 hF3 hgen j hj1 hu ho
    let I : Ideal (regularOff2 j) := (Ideal.span {f}).comap ψ.symm
    have hrf : (Ideal.span {f}).IsRadical := fun y hy => by
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hy
      exact Ideal.mem_span_singleton.mpr
        (hFrameEstimate.squarefree.isRadical n y (Ideal.mem_span_singleton.mp hn))
    have hI0 : I ≠ ⊥ := by
      intro h
      have hm : ψ f ∈ I := by simp [I]
      rw [h, Ideal.mem_bot, map_eq_zero_iff _ ψ.injective] at hm
      exact hfm.ne_zero hm
    obtain ⟨Δ, h, h', hΔ⟩ := hBControl F C x j I hx hI0 (hrf.comap ψ.symm)
    refine ⟨⟨C, x, Δ, h, h'⟩, u, hu, fun hx' => not_le.mpr ho ((hx.2 u).2 hx'), hfm, fun p => ?_⟩
    rw [← Ideal.mem_span_singleton, ← hΔ (Polynomial.aeval u p) (ψ p) (hψ p).symm]
    simp [I]

end ArithmeticCore.SmoothCurveData
