/- Reading edition
Defines a degenerate cone with empty auxiliary variables and zero ideal and shows it gives
a period polynomial encoding of the one-variable example atlas via renaming equivalences.
-/

module
public import P.AbelianHeights.C.ConeAtlasAndWittRepresentationCriteria
public import P.AbelianHeights.A.AffineLineToyAtlas

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation.AffineLineExample

open MvPolynomial

noncomputable abbrev trivialCone : Cone where
  θ := Unit
  η := Empty
  Φ := Unit
  A := Unit
  wt := Empty.elim
  I := ⊥
  blockOfSubmodules _ hG _ := by rw [Ideal.mem_bot.1 hG, map_zero]; exact zero_mem _
  integral y := y.elim
  k₁ := 0
  W _ := 1
  weightedHomogeneous _ := isWeightedHomogeneous_one _ _
  bound _ := ∅
  eqn _ _ := 0
  genMem _ _ := zero_mem _
  Δ _ := 1
  homogeneous2 _ := ⟨0, isWeightedHomogeneous_one _ _⟩
  dvd2 _ := by simp
  span _ _ hG := by rw [Ideal.mem_bot.1 hG, mul_zero]; exact zero_mem _

variable (k : Type) [Field k] [CharP k 2]

noncomputable def trivialPeriodEncoding : trivialCone.AtlasPresentation (affineLineAtlas k) where
  toBase := (renameEquiv ℤ (Equiv.sumEmpty Unit Empty)).toRingEquiv.toRingHom
  projection2 := (renameEquiv k (Equiv.sumEmpty Unit Empty)).toAlgHom
  quotientSurjective := (renameEquiv ℤ _).surjective
  projectionSurjective := (renameEquiv k _).surjective
  kerProjection := (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv ℤ _).injective
  mapBot2 := by
    rw [Ideal.map_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv k _).injective
  redToBase G := map_rename _ _ G
  exists_homogeneous_chart_numerator d c hc := by
    refine ⟨rename Sum.inl c, ?_, ?_⟩
    · have h : trivialCone.lossWeight = 1 := by
        funext l
        rcases l with _ | l
        exacts [rfl, l.elim]
      rw [h]
      exact IsHomogeneous.rename_isHomogeneous hc
    · exact (rename_rename _ _ c).trans (rename_id_apply c)
  index := Function.Embedding.refl _
  final_consequence _ _ := ()
  frame_eq _ _ := by simp
  jacobianEq _ := (map_one _).symm
  mapSpec φ h := (h ⟨φ, rfl⟩).elim
  covers _ _ x _ _ := example_atlas_padded_refines k x
  regular x _ _ := ⟨example_atlas_regular k _, (), by simp⟩

end ArithmeticCore.AbelianHeights2.SlotRelation.AffineLineExample
