/- Reading edition
Uses the affine boundary equation to show that a point whose affine coordinate specializes
to a value other than zero or one avoids the boundary.
-/

module

public import P.Vojta.P.ProjectiveLineAbcReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

private lemma aeval_boundaryPoly2 {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (boundaryPoly.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [boundaryPoly]

private lemma chart_value_zero_eq_mul_sub_one :
    boundaryFn 0 = lineParameter * (lineParameter - 1) := by
  refine (aeval_boundaryPoly2 (A := projectiveLineModel.K)
    (fun i => lineCoordinates i / lineCoordinates 0)).trans ?_
  change (1 : projectiveLineModel.K) / 1 * (lineParameter / 1) * (lineParameter / 1 - 1 / 1) = _
  ring

private lemma residue_mul_sub_one_eq_zero (hBoundaryGen : BoundaryIdealChartEquations)
    (y : projectiveLine) (hy : y ∈ boundaryIdeal.support)
    (s : projectiveLine.presheaf.stalk y)
    (hs : algebraMap (projectiveLine.presheaf.stalk y) projectiveLine.functionField s =
      affineCoordinate) :
    (projectiveLine.residue y).hom s * ((projectiveLine.residue y).hom s - 1) = 0 := by
  have hRecover : y ∈ chartOpen 0 := (affine_coord_regular_iff y).1.2 ⟨s, hs⟩
  obtain ⟨h, hSpan, hGerm3⟩ := hBoundaryGen 0
  have hh : h ∈ boundaryIdeal.ideal (lineAffineChart 0) := by
    rw [hSpan]
    exact Ideal.subset_span rfl
  have hZeroTerm := (Scheme.IdealSheafData.mem_support_iff_of_mem
    (U := lineAffineChart 0) hRecover).1 hy
  have hUnit : ¬ IsUnit (projectiveLine.presheaf.germ (chartOpen 0) y hRecover h) :=
    fun hu => (Scheme.mem_zeroLocus_iff _ _ _).1 hZeroTerm h hh
      ((Scheme.mem_basicOpen projectiveLine h y hRecover).2 hu)
  have hg : projectiveLine.presheaf.germ (chartOpen 0) y hRecover h = s * (s - 1) := by
    apply IsFractionRing.injective (projectiveLine.presheaf.stalk y)
      projectiveLine.functionField
    rw [hGerm3, chart_value_zero_eq_mul_sub_one, map_mul, map_sub, map_one, hs]
    rfl
  rw [← map_one (projectiveLine.residue y).hom, ← map_sub, ← map_mul, ← hg]
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hUnit)

theorem avoid_boundary_of_chart_equations : AvoidBoundaryOfChartEquations := by
  intro hBoundaryGen F _ _ P s x hs hx hx0 hx1 hmem
  have hres : (projectiveLineModel.X.residue P.pt).hom s *
      ((projectiveLineModel.X.residue P.pt).hom s - 1) = 0 :=
    residue_mul_sub_one_eq_zero hBoundaryGen P.pt hmem s hs
  have hVal2 := congrArg P.iso hres
  rw [map_mul, map_sub, map_one, hx, map_zero] at hVal2
  rcases mul_eq_zero.1 hVal2 with h0 | h1
  · exact hx0 h0
  · exact hx1 (sub_eq_zero.1 h1)

end ArithmeticCore.V.SchemeSetting2
