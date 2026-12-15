/- Reading edition
Shows schemes realizing model charts are reduced, nonempty, quasi-compact and of finite
type, that realization is stable under isomorphism, and uses a resolution hypothesis to
assemble a scheme step.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds

noncomputable section

open CategoryTheory AlgebraicGeometry ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2

namespace ModelScheme

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem realizesModelCharts_finiteType_reduced {Y : ImportedModel k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (h : IsChartCover Y f) :
    LocallyOfFiniteType f ∧ QuasiCompact f ∧ IsReduced X ∧ Nonempty X := by
  obtain ⟨ι, η, hι, hcov, -⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers (Fin (Y.M + 1))
    (fun b => Spec (CommRingCat.of (Y.chart2 b))) ι hcov
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite (Fin (Y.M + 1)))
  have : ∀ b, IsReduced (𝒰.X b) := fun b =>
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (Y.chart2 b))))
  have : ∀ b, CompactSpace (𝒰.X b) := fun b =>
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (Y.chart2 b))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
        (Q := RingHom.FiniteType)
    refine IsZariskiLocalAtSource.of_openCover 𝒰 fun b => ?_
    change LocallyOfFiniteType (ι b ≫ f)
    rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
  · have := 𝒰.compactSpace
    infer_instance
  · exact IsReduced.of_openCover _ 𝒰
  · exact ⟨(ι 0).base (Classical.arbitrary _)⟩

theorem realizesModelCharts_comp_iso {Y : ImportedModel k K} {X X' : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (g : X' ⟶ X) [IsIso g] (h : IsChartCover Y f) : IsChartCover Y (g ≫ f) := by
  obtain ⟨ι, η, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, η ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

end ModelScheme

theorem model_scheme_resolution_step
    (resolution : ∃ R : SchemeGeometry.ResolutionRule.{0}, SchemeGeometry.isStrongResolution R) :
    SmoothModelExistenceStep := by
  intro hS hB k K _ _ _ _ ⟨Y₀⟩
  obtain ⟨R, hR⟩ := resolution
  obtain ⟨X, f, hWAuxiliary⟩ := hS k K Y₀
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ModelScheme.realizesModelCharts_finiteType_reduced hWAuxiliary
  obtain ⟨hOff2, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  have htop : Nonempty (R k X f).top :=
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).finalMap ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩
  have key : ∀ i, i ≤ (R k X f).length →
      ∃ Y : ImportedModel k K, IsChartCover Y ((R k X f).structureMap2 i ≫ f) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hd : (R k X f).dropUnit (Nat.zero_le 0) = 𝟙 _ := by
        rw [SchemeGeometry.BlowupSequence2.dropUnit, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
          Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      have : IsIso ((R k X f).structureMap2 0) := by
        rw [SchemeGeometry.BlowupSequence2.structureMap2, hd]
        infer_instance
      exact ⟨Y₀, ModelScheme.realizesModelCharts_comp_iso _ hWAuxiliary⟩
    | succ i ih =>
      intro hi
      obtain ⟨thirdMatrix, hYPos⟩ := ih (Nat.le_of_succ_le hi)
      have hNonzero : Nonempty ((R k X f).modelOver (i + 1)) := ⟨((R k X f).dropUnit hi).base htop.some⟩
      obtain ⟨Y', hY'⟩ := hB k K thirdMatrix _ _ _ ((R k X f).stepMap2 i) ((R k X f).center i) hYPos
        ((R k X f).stepSpec i hi) hNonzero
      refine ⟨Y', ?_⟩
      rw [← (R k X f).transition_comp_structure_map (Nat.le_succ i), Category.assoc]
      exact hY'
  obtain ⟨Y, hY⟩ := key _ le_rfl
  refine ⟨Y, fun b => ?_⟩
  obtain ⟨ι, _, hι, _, _⟩ := hY
  have := (hι b).1
  have : Smooth ((R k X f).structureMap2 (R k X f).length ≫ f) := hOff2
  have hs : Smooth (ι b ≫ (R k X f).structureMap2 (R k X f).length ≫ f) := inferInstance
  rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs
  exact RingHom.smooth_algebraMap.mp hs

end ArithmeticCore.Hyperbolic2
