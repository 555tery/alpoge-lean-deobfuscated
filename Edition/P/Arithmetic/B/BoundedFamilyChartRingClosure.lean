/- Reading edition
Shows that chart rings of a bounded family contain one another and derives height control
for trace coefficients of products of trivialized sections.
-/

module
public import P.Arithmetic.B.BoundedDatumFamiliesAndReindexing
public import P.Arithmetic.C.ChartFrameDegreeAndLocalBounds
public import P.Arithmetic.H.HeightControlledEquationTraceTables

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace BoundedDatumFamily

variable {s : WeightedBasisSetup} {d : ℕ} {Ω : Type} (V : BoundedDatumFamily s d Ω)

abbrev chartRing3 (c : s.σ.Γ) : Subring (∀ o, (V.X o).K) :=
  rationalFamilyRing (fun o => (V.X o).F) V.J (fun o => (V.C o).chartX3 c) fun o => (V.C o).chartY3 c

theorem exists_chart_equation (c : s.σ.Γ) (o : Ω) : ∃ G, (V.X o).IsFourCanonicalChart (V.e o) (V.exists_bounded_coeffs_det_ne_zero c) G :=
  ⟨_, (V.C o).localCharts c⟩

theorem weight_four_span_and_bound (o : Ω) : (V.X o).IsHeightBoundedBasis (V.J o) (V.e o) :=
  (V.admissible o).toIsHeightBoundedBasis

theorem exists_monic_common_lift (c : s.σ.Γ) : ∃ G : V.coefficientRing[X][Y], G.Monic ∧
    ∀ o, (V.C o).G c = G.map (mapRingHom (heightControlledRing.value2 o)) := by
  obtain ⟨G, hm, -, hG⟩ := exists_uniform_monic_plane_equation s.σ.two_le V.weight_four_span_and_bound (V.exists_chart_equation c)
  exact ⟨G, hm, fun o => ((V.C o).localCharts c).plane_model.unique2 (hG o).plane_model⟩

theorem chartRing_le_chartRing (c c' : s.σ.Γ) : V.chartRing3 c ≤ V.chartRing3 c' := by
  obtain ⟨hx, hy⟩ := chart_ratios_mem_chart_ring s.σ.two_le V.weight_four_span_and_bound (V.exists_chart_equation c') (V.exists_bounded_coeffs_det_ne_zero c)
  exact rationalFamilyRing.rational_family_ring_le_of_mem hx hy

theorem aeval_mem_rationalFamilyRing {x y w : ∀ o, (V.X o).K} (hw : w ∈ rationalFamilyRing (fun o => (V.X o).F) V.J x y)
    (Q : V.coefficientRing[X]) :
    (fun o => aeval (w o) (Q.map (heightControlledRing.value2 o))) ∈ rationalFamilyRing (fun o => (V.X o).F) V.J x y := by
  convert rationalFamilyRing.eval_mem_of_mem hw hw (Polynomial.C Q) using 1
  funext o
  rw [evalBivariateAt_eq, Polynomial.map_C, aevalAeval_C]
  rfl

theorem exists_lift_of_natDegree_le : ∃ Q : V.coefficientRing[X], Q.natDegree ≤ s.β.d ∧ ∀ o, Q.map (heightControlledRing.value2 o) = (V.C o).π :=
  heightControlledRing.exists_poly_of_bounded_degree_coeff_mem _ _ (fun o => (V.C o).monic.2) V.coeffInt

theorem polar_mem_chartRing (c : s.σ.Γ) : (fun o => (V.C o).chartDerivative2 c) ∈ V.chartRing3 c := by
  obtain ⟨G, -, hG⟩ := V.exists_monic_common_lift c
  convert rationalFamilyRing.eval_mem2 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).chartX3 c)
    (y := fun o => (V.C o).chartY3 c) (derivative G) using 1
  funext o
  rw [evalBivariateAt_eq, ChartFrameData.chartDerivative2, hG o, derivative_map]

theorem line_coord_mem_base_chartRing (η : s.LineIndex) : (fun o => (V.C o).lineParameter2 η) ∈ V.chartRing3 s.σ.baseChart := by
  rcases η with c | v
  · exact (chart_ratios_mem_chart_ring s.σ.two_le V.weight_four_span_and_bound (V.exists_chart_equation s.σ.baseChart) (V.exists_bounded_coeffs_det_ne_zero c)).1
  · obtain ⟨Q, -, hQ⟩ := V.exists_lift_of_natDegree_le
    have hπ := V.aeval_mem_rationalFamilyRing (rationalFamilyRing.x_mem (F := fun o => (V.X o).F) (H := V.J)
      (x := fun o => (V.C o).chartX3 s.σ.baseChart) (y := fun o => (V.C o).chartY3 s.σ.baseChart)) Q
    have ha : ∀ i, (fun o => algebraMap (V.X o).F (V.X o).K ((V.C o).a i)) ∈ V.chartRing3 s.σ.baseChart :=
      fun i => rationalFamilyRing.algebra_map_mem (⟨_, V.value_mem_filtration i⟩ : V.coefficientRing)
    convert rationalFamilyRing.div_mem_regularSubalgebra (sub_mem hπ (ha v.1.2.1)) (sub_mem (ha v.1.2.2) (ha v.1.2.1)) using 1
    funext o
    simp [ChartFrameData.lineParameter2, hQ]

theorem line_factor_mem_base_chartRing (η : s.LineIndex) : (fun o => (V.C o).lineMultiplier η) ∈ V.chartRing3 s.σ.baseChart := by
  rcases η with c | v
  · exact pow_mem (V.chartRing_le_chartRing c _ (V.polar_mem_chartRing c)) _
  · let r : IndexQuadruple (Fin s.β.r) → V.coefficientRing := fun q => ⟨fun o => Difference.differenceRatio (V.C o).a q, by
      have ha := V.value_mem_filtration
      convert mul_mem (sub_mem (ha q.1) (ha q.2.1)) (heightControlledRing.inv_mem_regularSubalgebra (sub_mem (ha q.2.2.1) (ha q.2.2.2)))
        using 1
      funext o
      simp [Difference.differenceRatio, div_eq_mul_inv]⟩
    convert V.aeval_mem_rationalFamilyRing (V.line_coord_mem_base_chartRing (.inr v)) (markedSetPolynomial r v) using 1
    funext o
    rw [← map_markedSetPolynomial]
    rfl

theorem triv_mem_base_chartRing (η : s.LineIndex) {k : ℕ} {f : ∀ o, (V.X o).K}
    (hf : BoundedSectionFamily V.X V.J V.e (V.exists_bounded_coeffs_det_ne_zero s.σ.baseChart) k f) :
    (fun o => ((V.C o).eventual_base_mem η).triv k (f o)) ∈ V.chartRing3 s.σ.baseChart := by
  obtain ⟨G, -, hG⟩ := V.exists_monic_common_lift s.σ.baseChart
  have hr := rationalFamilyRing.derivation_ratio_mem (G := G) (fun o => by
    rw [← hG o]; exact ((V.C o).localCharts _).plane_model) (fun o => derivativeWrt (V.X o).F (V.X o).x) (V.line_coord_mem_base_chartRing η)
  have := mul_mem (mul_mem hf.bounded (pow_mem (V.line_factor_mem_base_chartRing η) k)) (pow_mem (rationalFamilyRing.inv_mem_regularSubalgebra hr) k)
  convert this using 1
  funext o
  obtain ⟨h1, h2⟩ := (V.C o).line_differential_reciprocal η
  have h0 := ((V.C o).localCharts s.σ.baseChart).ne_zero_of_ne_zero.2.2
  have hq := right_ne_zero_of_mul_eq_one h2
  have ht := eq_inv_of_mul_eq_one_left h2
  simp only [Frame.triv_apply, ChartFrameData.eventual_base_mem, Pi.mul_apply, Pi.pow_apply]
  rw [ht]
  field_simp
  ring

theorem trace_prod_triv_coeff_mem (hT : ChartTreeHypotheses) (η : s.LineIndex) {k m : ℕ} {b : Fin m → ∀ o, (V.X o).K}
    (hb : ∀ a, BoundedSectionFamily V.X V.J V.e (V.exists_bounded_coeffs_det_ne_zero s.σ.baseChart) k (b a)) (γ : Fin m → ℕ) (i : ℕ) :
    (fun o => ((((V.C o).selectedLineFrames hT).frame η).tracePoly
      (∏ a, (((V.C o).selectedLineFrames hT).frame η).triv k (b a o) ^ γ a)).coeff i) ∈
        heightControlledRing (fun o => (V.X o).F) V.J := by
  rcases isEmpty_or_nonempty Ω with hOmegaPos | ⟨⟨pt0⟩⟩
  · convert zero_mem (heightControlledRing (fun o => (V.X o).F) V.J)
  have hu : (fun o => ∏ a, ((V.C o).eventual_base_mem η).triv k (b a o) ^ γ a) ∈ V.chartRing3 (s.lineChart η) := by
    refine V.chartRing_le_chartRing s.σ.baseChart _ ?_
    convert prod_mem fun a (_ : a ∈ Finset.univ) => pow_mem (V.triv_mem_base_chartRing η (hb a)) (γ a) using 1
    funext o
    simp [Finset.prod_apply]
  have hreg : ∀ o, ((V.C o).eventual_base_mem η).IsIntegralOverParameter (∏ a, ((V.C o).eventual_base_mem η).triv k (b a o) ^ γ a) := fun o =>
    IsIntegral.prod _ fun a _ => (((V.C o).pluricanonical_frame_bounds hT k).isBounded η (b a o) ((hb a).mem o)).1.pow _
  obtain ⟨G, hGAux2, hG⟩ := V.exists_monic_common_lift (s.lineChart η)
  have hdeg : G.natDegree = s.σ.chartDegree2 := by
    rw [← hGAux2.natDegree_map (mapRingHom (heightControlledRing.value2 pt0)), ← hG pt0,
      ((V.C pt0).localCharts _).natDegree_eq3 s.σ.two_le]
    rfl
  have hGEstimate : MonicOfDegree s.σ.chartDegree2 G := ⟨by rw [← hdeg]; exact hGAux2.coeff_natDegree, hdeg.le⟩
  have hn : 0 < s.σ.chartDegree2 := by
    have := s.σ.two_le
    unfold RectangleRepresentation.chartDegree2
    omega
  have hxy : ∀ o, IsPlaneModel ((V.C o).chartX3 (s.lineChart η)) ((V.C o).chartY3 (s.lineChart η))
      (G.map (mapRingHom (heightControlledRing.value2 o))) := fun o => by
    rw [← hG o]
    exact ((V.C o).localCharts _).plane_model
  rcases η with c | v
  · let L : PlaneCoordinateData Empty V.coefficientRing := ⟨G, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩
    exact tracePoly_coeff_mem (L := L) hn one_pos ⟨hGEstimate, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
      hxy (fun o => by simp [L, PlaneCoordinateData.filtrationRingMap, PlaneCoordinateData.coord2, PlaneCoordinateData.coordPoly3, ChartFrameData.eventual_base_mem,
        ChartFrameData.lineParameter2, WeightedBasisSetup.lineChart]) hu hreg i
  · obtain ⟨Q, hQAux, hQ⟩ := V.exists_lift_of_natDegree_le
    have ha := V.value_mem_filtration
    have hNonzero : ∀ o, (V.C o).a v.1.2.2 - (V.C o).a v.1.2.1 ≠ 0 := fun o =>
      sub_ne_zero.2 ((V.C o).injective.ne (Ne.symm v.2.1))
    let L : PlaneCoordinateData Empty V.coefficientRing := ⟨G, Q, ⟨_, ha v.1.2.1⟩, ⟨_, sub_mem (ha v.1.2.2) (ha v.1.2.1)⟩,
      ⟨_, heightControlledRing.inv_mem_regularSubalgebra (sub_mem (ha v.1.2.2) (ha v.1.2.1))⟩, 1, Empty.elim, Empty.elim⟩
    have hQEq : MonicOfDegree s.β.d Q := ⟨Subtype.ext <| funext fun o => by
      simpa [coeff_map, (V.C o).monic.1] using congrArg (fun P => P.coeff s.β.d) (hQ o), hQAux⟩
    have hunit : L.ρ * L.leadingCoeff2 = 1 := Subtype.ext <| funext fun o => by
      simp [L, hNonzero o]
    exact tracePoly_coeff_mem (L := L) hn s.β.d_pos ⟨hGEstimate, hQEq, hunit⟩
      hxy (fun o => by simp [L, PlaneCoordinateData.filtrationRingMap, PlaneCoordinateData.coord2, PlaneCoordinateData.coordPoly3, ChartFrameData.eventual_base_mem,
        ChartFrameData.lineParameter2, WeightedBasisSetup.lineChart, hQ, div_eq_inv_mul]) hu hreg i

end BoundedDatumFamily

end ArithmeticCore.FrobeniusProjectiveFiltration
