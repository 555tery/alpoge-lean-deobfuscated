/- Reading edition
Establishes base change formulas for chart coordinates and pluricanonical sections, then
recovers coordinate numerator identities from compatible chart data.
-/

module
public import P.Arithmetic.B.BoundedDatumFamiliesAndReindexing
public import P.Arithmetic.R.RectangleAtlasConstruction

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e)

omit C in
theorem aeval_aeval_map_eq_algebra_map (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.closure2))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

theorem shifted_weierstrass_x_transcendental (c : s.σ.Γ) : Transcendental X.F (C.chartX3 c) :=
  (C.localCharts c).plane_model.transcendental

theorem differential_change_mul_eq_one (c : s.σ.Γ) :
    derivativeWrt X.closure2 (algebraMap X.K X.L (C.chartX3 c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (derivativeWrt X.F X.x (C.chartX3 c)) = 1 := by
  have hx := separating_of_transcendental_map X.closure2 X.L X.transcendental
  have hu := separating_of_transcendental_map X.closure2 X.L (C.shifted_weierstrass_x_transcendental c)
  rw [differential_base_change X.closure2 X.L X.transcendental, mul_comm, ← derivative_chain_rule2 hx hu, derivative_self hx]

theorem section_eval_map_of_numerator (c : s.σ.Γ) {k : ℕ} {w : X.K} {N : X.F[X][Y]}
    (hN : X.PluricanonicalNumerator (C.chartX3 c) (C.chartY3 c) (C.G c) k w N) :
    normalizedEval (algebraMap X.K X.L (C.chartX3 c)) (algebraMap X.K X.L (C.chartY3 c))
        ((C.G c).map (mapRingHom (algebraMap X.F X.closure2))) s.σ.chartDegree2 k
        (N.map (mapRingHom (algebraMap X.F X.closure2))) =
      algebraMap X.K X.L w * derivativeWrt X.closure2 (algebraMap X.K X.L (C.chartX3 c)) (algebraMap X.K X.L X.x) ^ k := by
  obtain ⟨-, hP, -⟩ := (C.localCharts c).ne_zero_of_ne_zero
  have h1 := congrArg (algebraMap X.K X.L) hN.eq
  have h2 := C.differential_change_mul_eq_one c
  have hP' : algebraMap X.K X.L (C.chartDerivative2 c) ≠ 0 := (_root_.map_ne_zero _).2 hP
  rw [normalizedEval, derivative_map, aeval_aeval_map_eq_algebra_map, aeval_aeval_map_eq_algebra_map,
    div_eq_iff (pow_ne_zero _ hP')]
  simp only [map_mul, map_pow] at h1
  have h3 : (derivativeWrt X.closure2 (algebraMap X.K X.L (C.chartX3 c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (derivativeWrt X.F X.x (C.chartX3 c))) ^ k = 1 := by rw [h2, one_pow]
  have hn : s.σ.chartDegree2 = 8 * s.σ.g - 8 := rfl
  rw [hn]
  linear_combination (-(algebraMap X.K X.L (aevalAeval (C.chartX3 c) (C.chartY3 c) N))) * h3 +
    derivativeWrt X.closure2 (algebraMap X.K X.L (C.chartX3 c)) (algebraMap X.K X.L X.x) ^ k * h1

omit C in
theorem chart_x_algebra_map (u : Fin 3 → X.K) :
    chartX (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (chartX u) :=
  (map_div₀ _ _ _).symm

omit C in
theorem chart_y_algebra_map (u : Fin 3 → X.K) :
    chartY (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (chartY u) :=
  (map_div₀ _ _ _).symm

theorem section_value_map_of_numerator {Nf : s.σ.coefficientSpace → X.F[X][Y]} {W : s.σ.coefficientSpace → X.K} (u : s.σ.coefficientSpace)
    (hN : X.PluricanonicalNumerator (C.chartX3 s.σ.baseChart) (C.chartY3 s.σ.baseChart) (C.G s.σ.baseChart) (s.σ.wt u) (W u)
      (Nf u)) :
    s.σ.sectionValue3 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L (C.chartY3 s.σ.baseChart))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.closure2)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.closure2))) u =
      algebraMap X.K X.L (W u) *
        derivativeWrt X.closure2 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L X.x) ^ s.σ.wt u :=
  C.section_eval_map_of_numerator _ hN

theorem chart_coordinates_eq_algebra_map {Nf : s.σ.coefficientSpace → X.F[X][Y]} {W : s.σ.coefficientSpace → X.K} {t : X.F} (ht : t ≠ 0)
    (hW : ∀ u, W u ∈ X.indexedComponent (s.σ.wt u))
    (hN : ∀ u, X.PluricanonicalNumerator (C.chartX3 s.σ.baseChart) (C.chartY3 s.σ.baseChart) (C.G s.σ.baseChart) (s.σ.wt u)
      (W u) (Nf u))
    (hRecover : ∀ c j, W (s.σ.s c j) = t • evalLinearTriple e (la c) j) :
    s.σ.IsPlaneAtlas (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L (C.chartY3 s.σ.baseChart))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.closure2)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.closure2))) ∧
      (∀ c, s.σ.chartX3 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L (C.chartY3 s.σ.baseChart))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.closure2)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.closure2))) c = algebraMap X.K X.L (C.chartX3 c)) ∧
      ∀ c, s.σ.chartY3 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L (C.chartY3 s.σ.baseChart))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.closure2)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.closure2))) c = algebraMap X.K X.L (C.chartY3 c) := by
  have hu0 := C.shifted_weierstrass_x_transcendental s.σ.baseChart
  have hContN : ∀ c j, s.σ.chartTriple (algebraMap X.K X.L (C.chartX3 s.σ.baseChart))
      (algebraMap X.K X.L (C.chartY3 s.σ.baseChart)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.closure2)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.closure2))) c j =
      algebraMap X.F X.closure2 t • (algebraMap X.K X.L (evalLinearTriple e (la c) j) *
        derivativeWrt X.closure2 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L X.x) ^ 4) := by
    intro c j
    have h := C.section_value_map_of_numerator (s.σ.s c j) (hN (s.σ.s c j))
    rw [s.σ.sectionWeight c j, hRecover c j] at h
    rw [RectangleRepresentation.chartTriple, ← s.σ.sectionWeight c j]
    refine h.trans ?_
    rw [s.σ.sectionWeight c j, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply X.F X.closure2 X.L]
    ring
  have hmem : ∀ u, s.σ.sectionValue3 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart))
      (algebraMap X.K X.L (C.chartY3 s.σ.baseChart)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.closure2)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.closure2))) u ∈
      pluricanonicalSpace X.closure2 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (s.σ.wt u) := by
    intro u
    rw [C.section_value_map_of_numerator u (hN u), ← differential_base_change X.closure2 X.L hu0, ← map_pow, ← map_mul]
    exact (mem_regularFunctions_change_parameter X.transcendental hu0).1 (hW u)
  have key := RectangleRepresentation.atlas_of_separating_charts (k := X.closure2) (K := X.L) (σ := s.σ) X.genusEq
    (separating_of_transcendental_map X.closure2 X.L X.transcendental) (s := fun c j => algebraMap X.K X.L (evalLinearTriple e (la c) j))
    (fun c => C.localCharts c) (chart_x_algebra_map _).symm (chart_y_algebra_map _).symm
    ((_root_.map_ne_zero _).2 ht) hContN hmem
    (fun P => by simpa only [chart_x_algebra_map, chart_y_algebra_map] using C.covers P) (fun P => C.simple P)
  refine ⟨key.1, fun c => (key.2.1 c).trans (chart_x_algebra_map _), fun c => (key.2.2 c).trans (chart_y_algebra_map _)⟩

theorem coordinate_numerator_eval_identity {x' : s.σ.ChartParameterIndex → X.closure2}
    (hx : RectangleRepresentation.RealizesPlaneAtlas x' (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L (C.chartY3 s.σ.baseChart)))
    (hG : ∀ c, RectangleRepresentation.equation2 x' c = (C.G c).map (mapRingHom (algebraMap X.F X.closure2)))
    (hcx : ∀ c, s.σ.chartX3 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L (C.chartY3 s.σ.baseChart))
      (RectangleRepresentation.equation2 x') (RectangleRepresentation.baseNumerator x') c = algebraMap X.K X.L (C.chartX3 c))
    (hCoeff3 : ∀ c, s.σ.chartY3 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L (C.chartY3 s.σ.baseChart))
      (RectangleRepresentation.equation2 x') (RectangleRepresentation.baseNumerator x') c = algebraMap X.K X.L (C.chartY3 c))
    {u : s.σ.coefficientSpace} {w : X.K} {Nf : X.F[X][Y]} (hNSpec2 : RectangleRepresentation.baseNumerator x' u = Nf.map (mapRingHom (algebraMap X.F X.closure2)))
    (hN : X.PluricanonicalNumerator (C.chartX3 s.σ.baseChart) (C.chartY3 s.σ.baseChart) (C.G s.σ.baseChart) (s.σ.wt u) w Nf)
    (c : s.σ.Γ) {M : X.F[X][Y]} (hM : RectangleRepresentation.chartNumerator x' c u = M.map (mapRingHom (algebraMap X.F X.closure2))) :
    aevalAeval (C.chartX3 c) (C.chartY3 c) M * derivativeWrt X.F X.x (C.chartX3 c) ^ s.σ.wt u =
      w * C.chartDerivative2 c ^ (s.σ.wt u * s.σ.chartDegree2) := by
  have hns : s.σ.sectionValue3 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart))
      (algebraMap X.K X.L (C.chartY3 s.σ.baseChart)) (RectangleRepresentation.equation2 x') (RectangleRepresentation.baseNumerator x') u =
      algebraMap X.K X.L w *
        derivativeWrt X.closure2 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L X.x) ^ s.σ.wt u := by
    simp only [RectangleRepresentation.sectionValue3, RectangleRepresentation.baseSectionEval]
    rw [hNSpec2, hG]
    exact C.section_eval_map_of_numerator _ hN
  have h := hx.pluricanonical_coordinate_identity c u
  rw [hns, hcx, hCoeff3, hM, hG, derivative_map, aeval_aeval_map_eq_algebra_map, aeval_aeval_map_eq_algebra_map] at h
  have hx0 := separating_of_transcendental_map X.closure2 X.L X.transcendental
  have hξ := separating_of_transcendental_map X.closure2 X.L (C.shifted_weierstrass_x_transcendental s.σ.baseChart)
  rw [derivative_chain_rule2 hξ hx0 (algebraMap X.K X.L (C.chartX3 c)),
    ← differential_base_change X.closure2 X.L X.transcendental (C.chartX3 c)] at h
  have hδ : derivativeWrt X.closure2 (algebraMap X.K X.L (C.chartX3 s.σ.baseChart)) (algebraMap X.K X.L X.x) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (C.differential_change_mul_eq_one s.σ.baseChart)
  refine (algebraMap X.K X.L).injective ?_
  simp only [map_mul, map_pow]
  refine mul_left_cancel₀ (pow_ne_zero (s.σ.wt u) hδ) ?_
  linear_combination (-1 : X.L) * h

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
