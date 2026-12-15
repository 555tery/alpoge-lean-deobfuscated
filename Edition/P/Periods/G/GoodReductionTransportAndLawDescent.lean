/- Reading edition
Constructs a group object isomorphism to transport good reduction and derives the local
group law from complex estimates by pulling them back along field homomorphisms.
-/

import P.Periods.G.GoodReductionStatementsOverAlgebraicClosure
import P.Periods.L.LocalRingExtensionsAndReduction

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaAlgebraization
namespace Reduction24

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem AreIsomorphic.nonempty_group_object_iso {K : AlgebraicIntermediateField2} {A B : AbelianVariety5 K} (h : AreIsomorphic A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    over_hom_ext_of_points (S := Set.univ) (Set.image_univ ▸ geometric_points_meet_locally_closed
      (algebraMap K AlgebraicClosureRat) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg Points4.toOverHom (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem good_reduction_of_isomorphic2 : GoodReductionIsogenyInvariant := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.nonempty_group_object_iso.map (· ≪≫ ψ)⟩

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.ThetaAlgebraization
namespace Reduction24

open NumberField MvPolynomial TensorProduct

theorem LocalChartIntegrality2.comap2 {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {ι F Ω : Type} [Field F] [Field Ω]
    {c : importedCharts A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : LocalChartIntegrality2 c O π (ψ.comp i) T) :
    LocalChartIntegrality2 c O π i (T.comap ψ) := by
  let c' : ProjectiveCoordinateCover A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, IsProjectiveNormalizer (T.comap ψ) x 1 ↔ IsProjectiveNormalizer T (fun k => ψ (x k)) 1 := by
    simp [IsProjectiveNormalizer]
  have co : ∀ {P : Points4 A i} {x}, c.HasChartCoordinates P.toSchemeHom x →
      c.HasChartCoordinates (Points4.mapPoints A ψ rfl P).toSchemeHom fun k => ψ (x k) :=
        fun h => ProjectiveCoordinateCover.HasProjectiveCoords.map c' ψ h
  refine ⟨fun P Q x y hx hy hxGen2 gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx hxGen2 => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 hxGen2) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.exists_projective_coords_of_local_ring (P - Q).toSchemeHom
    obtain ⟨a, rfl⟩ :=
      (ProjectiveCoordinateCover.HasProjectiveCoords.coordinates_iff_unit_smul c' (co hz)).1
      (map_sub (Points4.mapPoints A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (ProjectiveCoordinateCover.HasProjectiveCoords.coordinates_iff_unit_smul c' hz).2 ⟨_, rfl⟩,
      one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 hxGen2)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem local_group_law_of_complex_estimates : ChartIntegralityLocalToGlobal := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K AlgebraicClosureRat)).toAlgebra
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureRat := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgebraicClosureRat := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := nonempty_algHom_complex_of_countable K F
  have hw : w = IndexSet.primeOfPadicEmbedding (E.e.comp (algebraMap K AlgebraicClosureRat)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ :=
    exists_common_local_extension ψ ⟨e, fun _ => rfl⟩ (S := padicValuationSubring2 E.e) hR (Subring.ext fun z =>
    (IndexSet.val_le_one_iff_norm_le_one (E.e.comp (algebraMap K AlgebraicClosureRat))).symm.trans (hw ▸ .rfl))
  exact .comap2 _ (ψ.comp_algebraMap.symm ▸ law T hT)

end Reduction24

end
