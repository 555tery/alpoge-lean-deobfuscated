/- Reading edition
Combines birational coordinate comparisons with local disc bounds on a model to establish
valuative forms for the function field of a projective variety.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2

namespace ModelCoordinateComparison2

theorem eval_map_algebraMap_eq_aeval3 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : ComplexVec N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

theorem charZero_of_complex_algebra (k : Type) [Field k] [Algebra k ℂ] : CharZero k :=
  (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance

theorem valuative_forms_of_model_local_bounds (pointExists : ModelExists) (modelExists3 : SmoothModelExists)
    (leftExtension : ConeOfSmoothModel) (hEquivCriterion : Birational2) (hBounded10 : ValuativeFormsOfLocalDiscBounds)
    (k : Type) [Field k] [Algebra k ℂ] (V : ImportedProjVariety k) (n g : ℕ)
    (G : MvPolynomial (Fin (V.M + 1)) k) (hn : 0 < n) (hDim15 : HasTrdeg2 k V.functionField2 n)
    (hG : G.IsHomogeneous g) (hGNotMem2 : G ∉ V.ideal)
    (hMain35 : ∀ (Y : ImportedModel k V.functionField2) (C : Cone (Y.M + 1) n) (e e' : ℕ)
      (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      IsPuncturedClosedCone {y : ComplexVec (V.M + 1) | V.IsPoint2 y} → 0 < e →
      (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
      (∀ y ∈ C.periodPoints2, (fun i => aeval y (a i)) ∈ insert 0 {y : ComplexVec (V.M + 1) | V.IsPoint2 y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l) →
      ∀ y ∈ C.periodPoints2, aeval y h ≠ 0 → aeval (fun i => aeval y (a i)) G ≠ 0 →
        ∃ D, ∀ᶠ x in nhds y, C.hasTangentGrowthBound x D) :
    HasValuativeForms k V.functionField2 n := by
  have := charZero_of_complex_algebra k
  obtain ⟨Y₀⟩ := pointExists k V
  obtain ⟨Y, hY⟩ := modelExists3 k V.functionField2 ⟨Y₀⟩
  obtain ⟨C, hC⟩ := leftExtension k V.functionField2 n Y hDim15 hY
  obtain ⟨hclosed, e, e', a, b, h, he, hb, ha, hNonzero, hInCone3⟩ := hEquivCriterion k V Y C.periodPoints2 G g hC hG hGNotMem2
  refine hBounded10 k V.functionField2 n Y C (h * aeval a G) hn hDim15 hC hNonzero ?_
  intro y hy hy0
  rw [map_mul] at hy0
  have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
  have hEvalNeZero34 : aeval (fun i => aeval y (a i)) G ≠ 0 := by
    have := right_ne_zero_of_mul hy0
    rwa [aeval_eq_bind₁, aeval_bind₁] at this
  exact hMain35 Y C e e' a b h hclosed he hb ha hInCone3 y hy hh hEvalNeZero34

end ModelCoordinateComparison2

open ModelCoordinateComparison2 in
theorem open_intersection_valuative_step : ValuativeFormsOfConstantCurvesStep := by
  intro pointExists modelExists3 leftExtension hEquivCriterion hMain35 hBounded10 k _ _ V n hn hDim15 hOpenInter
  refine valuative_forms_of_model_local_bounds pointExists modelExists3 leftExtension hEquivCriterion hBounded10 k V n 0 1 hn hDim15
    (isHomogeneous_one _ _) (Ideal.IsPrime.ne_top' ∘ (Ideal.eq_top_iff_one _).mpr) ?_
  intro Y C e _ a b h hclosed he hb _ hInCone3 y hy hh _
  refine hMain35 (Y.M + 1) n (V.M + 1) e C {y : ComplexVec (V.M + 1) | V.IsPoint2 y}
    (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed hOpenInter he (fun i => (hb i).map _) ?_ y hy ?_
  · intro z hz
    simp only [eval_map_algebraMap_eq_aeval3]
    exact hInCone3 z hz
  · rwa [eval_map_algebraMap_eq_aeval3]

open ModelCoordinateComparison2 in
theorem model_coordinate_comparison_step : LeftConclusionOfModelAndBirational := by
  intro pointExists modelExists3 leftExtension hEquivCriterion hMain35 hBounded10 k _ _ V n e G hn hDim15 hG hGNotMem2 hMod
  refine valuative_forms_of_model_local_bounds pointExists modelExists3 leftExtension hEquivCriterion hBounded10 k V n e G hn hDim15 hG hGNotMem2 ?_
  intro Y C e₁ e₂ a b h hclosed he hb ha hInCone3 y hy hh hEvalNeZero34
  refine hMain35 (Y.M + 1) n (V.M + 1) e₁ e₂ C {y : ComplexVec (V.M + 1) | V.IsPoint2 y}
    {z | aeval z G = 0} (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed hMod he (fun i => (hb i).map _) (fun i => (ha i).map _) ?_ y hy
    ?_ ?_
  · intro z hz
    simp only [eval_map_algebraMap_eq_aeval3]
    exact hInCone3 z hz
  · rwa [eval_map_algebraMap_eq_aeval3]
  · simpa only [eval_map_algebraMap_eq_aeval3, Set.mem_ofPred_eq] using hEvalNeZero34

end ArithmeticCore.Hyperbolic2
