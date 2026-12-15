/- Reading edition
Packages the projective line as an explicit variety with coordinates one and the affine
coordinate, and proves its top differential form is nonzero and regular with pole order
two.
-/

module
public import P.Vojta.P.ProjectiveLineStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory MvPolynomial SmoothProjModel

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def lineCoords [IsIntegral projectiveLine] [Nonempty (chartOpen 0)] :
    Fin 2 → projectiveLine.functionField :=
  ![1, affineCoordinate]

private lemma isRegularAt_one [IsIntegral projectiveLine] (x : projectiveLine) :
    IsRegularAt2 x 1 :=
  ⟨1, map_one _⟩

private lemma adjoin_insert_one {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

private noncomputable def projectiveLineVariety [IsIntegral projectiveLine] [IsProper structureMorphism]
    [SmoothOfRelativeDimension 1 structureMorphism] [Nonempty (chartOpen 0)]
    (hNonzero : affineCoordNonzero) (hcov : chartsCover) (hmem : affineCoordRegularIff)
    (hreg : chartRegularFunctions) : SmoothProjModel ℚ where
  X := projectiveLine
  toBase := structureMorphism
  dim := 1
  algebra := functionFieldAlgebra2
  algebraMap_eq := rfl
  M := 1
  coord := lineCoords
  coordNeZero i := by
    fin_cases i
    · simp [lineCoords]
    · simpa [lineCoords] using hNonzero
  chart2 i := ⟨chartOpen i, Proj.isAffineOpen_basicOpen _ _ (X_mem_degree_one i) one_pos⟩
  mem_chart_iff2 b x := by
    fin_cases b
    · refine (hmem x).1.trans ?_
      simp [Fin.forall_fin_two, lineCoords, isRegularAt_one]
    · have ht : (affineCoordinate : projectiveLine.functionField) ≠ 0 := hNonzero
      refine (hmem x).2.trans ?_
      simp [Fin.forall_fin_two, lineCoords, isRegularAt_one, div_self ht]
  covers2 x := (hcov x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  regularIff b y := by
    let _ := functionFieldAlgebra2
    have ht : (affineCoordinate : projectiveLine.functionField) ≠ 0 := hNonzero
    fin_cases b
    · refine (hreg y).1.trans ?_
      have : (Set.range fun i => lineCoords i / lineCoords 0) = insert 1 {affineCoordinate} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, lineCoords, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, adjoin_insert_one]
    · refine (hreg y).2.trans ?_
      have : (Set.range fun i => lineCoords i / lineCoords 1) = insert 1 {affineCoordinate⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, lineCoords, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, adjoin_insert_one]

private lemma inv_sq_smul_iota_D {k K : Type} [Field k] [Field K] [Algebra k K] (t : K) :
    (1 / t) ^ 2 • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) =
      -exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, map_neg, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti,
    Derivation.leibniz_inv]
  simp [one_div]

section

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

variable [IsIntegral projectiveLine] [IsProper structureMorphism] [SmoothOfRelativeDimension 1 structureMorphism]
  [Nonempty (chartOpen 0)] (hNonzero : affineCoordNonzero) (hcov : chartsCover)
  (hmem : affineCoordRegularIff) (hreg : chartRegularFunctions)

private lemma coord_zero_eq_one : (projectiveLineVariety hNonzero hcov hmem hreg).coord 0 = 1 := rfl

private lemma coord_one_eq_affineCoord :
    (projectiveLineVariety hNonzero hcov hmem hreg).coord 1 = affineCoordinate := rfl

private noncomputable def affineCoordinateTopForm :
    ⋀[(projectiveLineVariety hNonzero hcov hmem hreg).K]^(projectiveLineVariety hNonzero hcov hmem hreg).dim
      Ω[(projectiveLineVariety hNonzero hcov hmem hreg).K⁄ℚ] :=
  exteriorPower.ιMulti (projectiveLineVariety hNonzero hcov hmem hreg).K 1
    fun _ => KaehlerDifferential.D ℚ (projectiveLineVariety hNonzero hcov hmem hreg).K affineCoordinate

private lemma dtForm_ne_zero (hdiff : affineCoordDifferentialNonzero) :
    affineCoordinateTopForm hNonzero hcov hmem hreg ≠ 0 := by
  intro h
  apply hdiff
  have := congrArg (exteriorPower.oneEquiv (projectiveLineVariety hNonzero hcov hmem hreg).K
    Ω[(projectiveLineVariety hNonzero hcov hmem hreg).K⁄ℚ]) h
  dsimp only [affineCoordinateTopForm] at this
  rw [exteriorPower.oneEquiv_ιMulti] at this
  exact this.trans (LinearEquiv.map_zero _)

private lemma dtForm_regular_order_two :
    (projectiveLineVariety hNonzero hcov hmem hreg).IsSaturatedForm ⊤ 2 (affineCoordinateTopForm hNonzero hcov hmem hreg) := by
  intro x
  rcases hcov x with hx | hx
  · obtain ⟨s, hs⟩ : IsRegularAt2 (X := (projectiveLineVariety hNonzero hcov hmem hreg).X) x affineCoordinate :=
      (hmem x).1.1 hx
    refine ⟨0, hx, (projectiveLineVariety hNonzero hcov hmem hreg).chart2 0, hx, 1, by simp, 1, fun _ => 1,
      fun _ _ => s, ?_⟩
    simp only [coord_zero_eq_one, hs, Finset.univ_unique, Finset.sum_singleton, map_one,
      one_mul, div_one, one_pow]
    rfl
  · obtain ⟨s, hs⟩ : IsRegularAt2 (X := (projectiveLineVariety hNonzero hcov hmem hreg).X) x affineCoordinate⁻¹ :=
      (hmem x).2.1 hx
    refine ⟨1, hx, (projectiveLineVariety hNonzero hcov hmem hreg).chart2 1, hx, 1, by simp, 1, fun _ => -1,
      fun _ _ => s, ?_⟩
    simp only [coord_zero_eq_one, coord_one_eq_affineCoord, hs, Finset.univ_unique,
      Finset.sum_singleton, map_one, one_mul, map_neg, neg_smul, one_smul]
    exact inv_sq_smul_iota_D (k := ℚ) (K := (projectiveLineVariety hNonzero hcov hmem hreg).K) affineCoordinate

end

theorem projective_line_model_of_statements : projectiveLineModelStatement := by
  intro hSetup12 hProp hsmooth hnon hcov hNonzero hmem hreg hdiff hPoint4
  have : IsIntegral projectiveLine := hSetup12
  have : IsProper structureMorphism := hProp
  have : SmoothOfRelativeDimension 1 structureMorphism := hsmooth
  have : Nonempty (chartOpen 0) := hnon 0
  obtain ⟨pt, iso, hiso⟩ := hPoint4
  exact ⟨projectiveLineVariety hNonzero hcov hmem hreg, rfl, ⟨⟨pt, iso, hiso⟩⟩, affineCoordinateTopForm hNonzero hcov hmem hreg,
    dtForm_ne_zero hNonzero hcov hmem hreg hdiff, dtForm_regular_order_two hNonzero hcov hmem hreg⟩

end ArithmeticCore.V.SchemeSetting2
