/- Reading edition
Constructs the smooth projective line model over ℚ with its standard charts, three-point
boundary ideal, local boundary equations and two rational differential forms.
-/

module
public import P.Vojta.L.LogFormCurveExampleAssembly

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory MvPolynomial NumberField

attribute [local instance] MvPolynomial.gradedAlgebra

instance projectiveLineIntegral : IsIntegral projectiveLine := projective_line_integral

instance structureMorphismProper : IsProper structureMorphism := projective_line_proper

instance structureMorphismSmoothDimOne : SmoothOfRelativeDimension 1 structureMorphism := projective_line_smooth

instance chartZeroNonempty : Nonempty (chartOpen 0) := projective_line_charts_nonempty 0

noncomputable def lineCoordinates : Fin 2 → projectiveLine.functionField :=
  ![1, affineCoordinate]

noncomputable def lineAffineChart (b : Fin 2) : projectiveLine.affineOpens :=
  ⟨chartOpen b, Proj.isAffineOpen_basicOpen _ _ (X_mem_degree_one b) one_pos⟩

private lemma is_regular_at_one (x : projectiveLine) : IsRegularAt2 x 1 :=
  ⟨1, map_one _⟩

private lemma adjoin_insert_one {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

noncomputable def projectiveLineModel : SmoothProjModel ℚ where
  X := projectiveLine
  toBase := structureMorphism
  dim := 1
  algebra := functionFieldAlgebra2
  algebraMap_eq := rfl
  M := 1
  coord := lineCoordinates
  coordNeZero i := by
    have ht : (affineCoordinate : projectiveLine.functionField) ≠ 0 := affine_coord_ne_zero
    fin_cases i
    · simp [lineCoordinates]
    · simpa [lineCoordinates] using ht
  chart2 := lineAffineChart
  mem_chart_iff2 b x := by
    fin_cases b
    · refine (affine_coord_regular_iff x).1.trans ?_
      simp [Fin.forall_fin_two, lineCoordinates, is_regular_at_one]
    · have ht : (affineCoordinate : projectiveLine.functionField) ≠ 0 := affine_coord_ne_zero
      refine (affine_coord_regular_iff x).2.trans ?_
      simp [Fin.forall_fin_two, lineCoordinates, is_regular_at_one, div_self ht]
  covers2 x := (projective_line_charts_cover x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  regularIff b y := by
    let _ := functionFieldAlgebra2
    have ht : (affineCoordinate : projectiveLine.functionField) ≠ 0 := affine_coord_ne_zero
    fin_cases b
    · refine (chart_regular_functions y).1.trans ?_
      have : (Set.range fun i => lineCoordinates i / lineCoordinates 0) =
          insert 1 {affineCoordinate} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, lineCoordinates, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, adjoin_insert_one]
    · refine (chart_regular_functions y).2.trans ?_
      have : (Set.range fun i => lineCoordinates i / lineCoordinates 1) =
          insert 1 {affineCoordinate⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, lineCoordinates, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, adjoin_insert_one]

section

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

noncomputable abbrev lineParameter : projectiveLineModel.K :=
  projectiveLineModel.coord 1

noncomputable def boundaryPoly : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  X 0 * X 1 * (X 1 - X 0)

noncomputable def exists_canonical_ncd_ample_weil : TopologicalSpace.Closeds projectiveLine :=
  ⟨ProjectiveSpectrum.zeroLocus gradedPieces {X 0 * X 1 * (X 1 - X 0)},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

noncomputable def boundaryIdeal : projectiveLine.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal exists_canonical_ncd_ample_weil

noncomputable def boundaryFn (b : Fin 2) : projectiveLineModel.K :=
  aeval (fun i => projectiveLineModel.coord i / projectiveLineModel.coord b)
    (boundaryPoly.map (algebraMap (𝓞 ℚ) ℚ))

noncomputable def lineForms :
    Fin 2 → ⋀[projectiveLineModel.K]^projectiveLineModel.dim
      Ω[projectiveLineModel.K⁄ℚ] :=
  ![exteriorPower.ιMulti _ _ fun _ => (lineParameter * (lineParameter - 1))⁻¹ •
      KaehlerDifferential.D ℚ projectiveLineModel.K lineParameter,
    exteriorPower.ιMulti _ _ fun _ => (lineParameter - 1)⁻¹ •
      KaehlerDifferential.D ℚ projectiveLineModel.K lineParameter]

end

end ArithmeticCore.V.SchemeSetting2
