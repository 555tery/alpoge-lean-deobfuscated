/- Reading edition
Shows the charts cover the group scheme and that pairwise overlaps are basic opens. Proves
the transition rule for coordinates and packages these facts as imported chart data that
satisfy the projective chart statement.
-/

import P.AdditionalResults.A.AffineChartCoordinateRing
import P.AdditionalResults.C.ClosedSetsCutByHomogeneousEquations

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial ArithmeticResults.LogCotangent2

noncomputable section

namespace ProjectiveChartRealization

theorem mem_iff_residueField_preimage_top {X : Scheme} (x : X) (U : X.Opens) : x ∈ U ↔ ⊤ ≤ X.fromSpecResidueField x ⁻¹ᵁ U := by
  constructor
  · intro h s _
    change (X.fromSpecResidueField x) s ∈ U
    rwa [Scheme.fromSpecResidueField_apply]
  · intro h
    obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstanceAs (Nonempty (PrimeSpectrum _))
    have hs := h (show s ∈ (⊤ : (Spec (X.residueField x)).Opens) from trivial)
    change (X.fromSpecResidueField x) s ∈ U at hs
    rwa [Scheme.fromSpecResidueField_apply] at hs

variable {K : Ground2} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : AbelianGroupModel K}
  {T : ProjectiveGroupFunctor ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.CoordinateFamily R ≃+ Additive (Over.mk (specMap2 (algebraMap K R)) ⟶ G.X)}
  (hψ : IsNatural T ψ)

omit hψ in
theorem exists_field_point_detecting_opens (x : G.X.left) : ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
    (f : Spec (.of L) ⟶ G.X.left), f ≫ G.X.hom = specMap2 (algebraMap K L) ∧
      ∀ U : G.X.left.Opens, x ∈ U ↔ ⊤ ≤ f ⁻¹ᵁ U :=
  ⟨G.X.left.residueField x, inferInstance,
    RingHom.toAlgebra (Spec.preimage (G.X.left.fromSpecResidueField x ≫ G.X.hom)).hom,
    G.X.left.fromSpecResidueField x, (Spec.map_preimage _).symm, mem_iff_residueField_preimage_top x⟩

theorem iSup_chartOpen_eq_top2 : ⨆ j : {j // T.degreeBound30 j}, chartOpen2 hψ j.1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨L, _, _, f, hK, hmem⟩ := exists_field_point_detecting_opens (G := G) x
  have hP := morphism_pointOfMorphism (ψ := ψ) f hK
  obtain ⟨j, y, hy⟩ := T.cover (pointOfMorphism (ψ := ψ) f hK)
  have h := (preimage_chartOpen_top_iff_coords hψ _ j).2 ⟨y, hy⟩
  rw [hP] at h
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨j, T.chartOf2 hy⟩, (hmem _).2 h⟩

variable {j : Fin (r + 1)} (hj : T.degreeBound30 j)

theorem chartOpen_inf_eq_basicOpen {i : Fin (r + 1)} (hi : T.degreeBound30 i) :
    chartOpen2 hψ j ⊓ chartOpen2 hψ i = G.X.left.basicOpen (ratio_const_of_sq_eq hψ hj i) := by
  ext x
  obtain ⟨L, _, _, f, hK, hmem⟩ := exists_field_point_detecting_opens (G := G) x
  have hP := morphism_pointOfMorphism (ψ := ψ) f hK
  rw [SetLike.mem_coe, SetLike.mem_coe, TopologicalSpace.Opens.mem_inf, hmem, hmem, hmem, ← hP]
  constructor
  · rintro ⟨hxj, hxi⟩
    exact (preimage_basic_open_iff_is_unit_value hxj _).2 ((mem_chart_iff_isUnit_coord hψ hj hi _ hxj).1 hxi)
  · intro hx
    have hxj : ⊤ ≤ _ ⁻¹ᵁ chartOpen2 hψ j :=
      hx.trans (Scheme.Hom.preimage_mono _ (G.X.left.basicOpen_le (ratio_const_of_sq_eq hψ hj i)))
    exact ⟨hxj, (mem_chart_iff_isUnit_coord hψ hj hi _ hxj).2 ((preimage_basic_open_iff_is_unit_value hxj _).1 hx)⟩

theorem coord_value_mul_transition {i : Fin (r + 1)} (hi : T.degreeBound30 i) {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ G.X.left) (h_i : ⊤ ≤ P ⁻¹ᵁ chartOpen2 hψ i) (hCoordJ : ⊤ ≤ P ⁻¹ᵁ chartOpen2 hψ j)
    (l : Fin (r + 1)) : value2 P _ (ratio_const_of_sq_eq hψ hj l) = value2 P _ (ratio_const_of_sq_eq hψ hj i) * value2 P _ (ratio_const_of_sq_eq hψ hi l) := by
  letI : Algebra K R := (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra
  have hK : P ≫ G.X.hom = specMap2 (algebraMap K R) := (Spec.map_preimage _).symm
  have hP := morphism_pointOfMorphism (ψ := ψ) P hK
  have hPointJ := chart_coords_eval_spec hψ hj (pointOfMorphism (ψ := ψ) P hK) (by rw [hP]; exact hCoordJ)
  have hPointI := chart_coords_eval_spec hψ hi (pointOfMorphism (ψ := ψ) P hK) (by rw [hP]; exact h_i)
  rw [hP] at hPointJ hPointI
  exact congrFun (T.compatible3 hPointJ hPointI) l

omit hj in
def toChartAtlas : G.importedCharts (r + 1) where
  degreeBound30 := T.degreeBound30
  domain j := chartOpen2 hψ j.1
  ratio j := ratio_const_of_sq_eq hψ j.2
  affine j := chartOpen_isAffineOpen j.2 hψ
  cover := iSup_chartOpen_eq_top2 hψ
  ratio_self2 j := ratio_self2 hψ j.2
  inf_eq i j := chartOpen_inf_eq_basicOpen hψ j.2 i.2
  ratio_mul _ _ P i j l hi hj := coord_value_mul_transition hψ j.2 i.2 P hi hj l
  generate j s := by
    obtain ⟨p, hp⟩ := exists_polynomial_section hψ j.2 s
    exact ⟨p, fun R _ e P h => hp R e P.left (Over.w P) h⟩

omit hj in
theorem hasCoords_iff_importedCoordinates (P : T.CoordinateFamily Algebraic2) (y : Fin (r + 1) → Algebraic2) :
    T.Has2 P y ↔ (toChartAtlas hψ).RepresentsPoint (ψ Algebraic2 P).toMul y := by
  constructor
  · rintro ⟨j, hy, hat⟩
    have hj := T.chartOf2 hat
    have h := (preimage_chartOpen_top_iff_coords hψ P j).2 ⟨_, hat⟩
    refine ⟨⟨j, hj⟩, h, hy, fun i => ?_⟩
    have e := congrFun (T.compatible3 hat (chart_coords_eval_spec hψ hj P h)) i
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [inv_mul_cancel₀ hy, _root_.one_mul] at e
    change y i = y j * value2 _ _ (ratio_const_of_sq_eq hψ hj i)
    rw [← e, ← _root_.mul_assoc, mul_inv_cancel₀ hy, _root_.one_mul]
  · rintro ⟨⟨j, hj⟩, h, hy, hWitness⟩
    refine ⟨j, hy, ?_⟩
    convert chart_coords_eval_spec hψ hj P h using 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hWitness i, ← _root_.mul_assoc, inv_mul_cancel₀ hy, _root_.one_mul]
    rfl

end ProjectiveChartRealization

open ProjectiveChartRealization in
theorem chart_structure_holds : ProjectiveChartRealization := by
  intro K G r κ ρ T ψ hψ
  exact ⟨⟨toChartAtlas hψ, fun _ => Iff.rfl, hasCoords_iff_importedCoordinates hψ⟩, closed_subset_cut_by_homogeneous hψ⟩

end

end AbelianSetting2.AbelianGroupModel
