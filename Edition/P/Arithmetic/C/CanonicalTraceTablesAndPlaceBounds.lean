/- Reading edition
Constructs scaled tables of characteristic polynomials and monomial traces, then bounds
their constraint coefficients at finite and infinite places under corresponding
hypotheses.
-/

module
public import P.Arithmetic.B.BoundedDatumFamiliesAndReindexing
public import P.Arithmetic.C.ChartFrameRealizationEvaluations
public import P.Arithmetic.H.HeightControlledEquationTraceTables
import P.Arithmetic.C.ChartBranchDataFunctoriality
import P.Arithmetic.A.ArchimedeanFrameEvaluationBounds
import P.Arithmetic.F.FrameOrderRingsAndIntegralCoefficients
import P.Arithmetic.N.NumberFieldHeightsAndLocalBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ}

structure EquationTraceTable.RepresentsEquationsAndTraces {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ}
    (t : EquationTraceTable κ N F) (η : Frame F K) (u : κ → K) : Prop where
  eqn : ∀ c, t.χ c = η.charPoly (u c)
  trace : ∀ γ, t.τ γ = η.tracePoly (∏ c, u c ^ (γ c : ℕ))

theorem ReducedBasisFamily.exists_canonical_scaled_chart_tables {Ω φ : Type} (V : ReducedBasisFamily hT s d Ω)
    {b : ChartBranchData s V.coefficientRing}
    (hb : ∀ o, (V.C o).CompatibleBranchData (V.f o) (b.filtrationRingMap (V.value2 o))) (sc : φ →
        ExtendedBasisIndex s.σ.g → V.coefficientRing) :
    ∃ t : ScaledChartTables s φ V.coefficientRing, t.scale = sc ∧
      (∀ o (c : LineSelection s φ), (t.filtrationRingMap (V.value2 o)).Valid2 c (b.filtrationRingMap (V.value2 o))) ∧
      ∀ o f η, ((t.filtrationRingMap (V.value2 o)).table f η).RepresentsEquationsAndTraces ((V.C o).eventual_base_mem η)
        fun c => V.value2 o (sc f c) • (V.C o).extendedFrameValues (V.f o) η c := by
  have hBAux6 : b.Valid2 :=
    ChartBranchData.Valid2.of_jointly_injective_maps heightControlledRing.values_jointly_detect_zero fun o =>
        (hb o).valid_of_compatible_branch_data
  have hn : 0 < s.σ.chartDegree2 := by have := s.σ.eight_le_chartDegree; omega
  have key := fun (f : φ) (η : s.LineIndex) =>
    exists_compatible_equation_trace_table (F := fun o => (V.X o).F) (K := fun o => (V.X o).K) (J := V.J)
      (x := fun o => (V.C o).chartX3 (s.lineChart η)) (y := fun o => (V.C o).chartY3 (s.lineChart η))
      (η := fun o => (V.C o).eventual_base_mem η) (D := (8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank) s.traceExponentCount hn
      (s.line_degree_pos η) (ChartBranchData.line_data_generator_change_conditions hBAux6.branch (sc f) η)
      (fun o => by rw [← ChartBranchData.line_data_map]; exact (hb o).plane_model _ η)
      (fun o => by rw [← ChartBranchData.line_data_map]; exact (hb o).denom_ne_zero3 _ η)
      (fun o => by rw [← ChartBranchData.line_data_map]; exact ((hb o).coord_eq_line_parameter _ η).symm)
      (fun o c => by
        rw [← ChartBranchData.line_data_map, (hb o).value_eq_smul]
        exact ((V.C o).extended_frame_values_bounded (fun i => (V.bounded i).mem o) η c).smul _)
  choose tb htBound5 using key
  refine ⟨⟨sc, tb⟩, rfl, fun o c f η _ => ?_, fun o f η => ⟨fun c => ?_, fun γ => ?_⟩⟩
  · change ((tb f η).filtrationRingMap (V.value2 o)).TableCompatibility
      ((b.filtrationRingMap (V.value2 o)).eventual_base_mem (fun i => V.value2 o (sc f i)) η) _ _
    rw [ChartBranchData.line_data_map]
    exact (htBound5 f η o).1
  · change ((tb f η).filtrationRingMap (V.value2 o)).χ c = _
    rw [(htBound5 f η o).2.1 c, ← ChartBranchData.line_data_map, (hb o).value_eq_smul]
  · change ((tb f η).filtrationRingMap (V.value2 o)).τ γ = _
    rw [(htBound5 f η o).2.2 γ, ← ChartBranchData.line_data_map]
    simp only [(hb o).value_eq_smul]

variable {F K κ : Type} [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ} {t : EquationTraceTable κ N F}
  {η : Frame F K} {u : κ → K}

theorem EquationTraceTable.RepresentsEquationsAndTraces.finite_place_le_one (h : t.RepresentsEquationsAndTraces η u)
    {l : HeightOneSpectrum (𝓞 F)}
    (hu : ∀ c, u c ∈ η.localIntegralClosure l) : ∀ z ∈ t.constraintCoeffs, FinitePlace.mk l z ≤ 1 := by
  rintro z (hz | hz)
  · obtain ⟨c, ij, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    exact (mk_le_one_iff_valuation_le_one l _).2 (Frame.charpoly_coeff_integral_coeffs (hu c) ij.2 ij.1)
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    exact (mk_le_one_iff_valuation_le_one l _).2
      (Frame.trace_integral_coeffs (prod_mem fun c _ => pow_mem (hu c) _) i)

theorem EquationTraceTable.RepresentsEquationsAndTraces.infinite_place_constraint_coeff_bound (h :
    t.RepresentsEquationsAndTraces η u) {v : InfinitePlace F} {B D n : ℕ}
    (hD : ∀ c, η.HasPoleBound2 D (u c)) (hn : η.degree3 ≤ n) (hB : n * D ≤ B) (hB' : Fintype.card κ * N * D ≤ B) {M : ℝ}
    (hM : 1 ≤ M) (hu : ∀ c, η.matrixHeight v B (u c) ≤ M) :
    ∀ z ∈ t.constraintCoeffs, v z ≤ lagrangeCoeffConstant B * 2 ^ n * M ^ (n + Fintype.card κ * N) := by
  have hC : (0 : ℝ) ≤ lagrangeCoeffConstant B := zero_le_one.trans (one_le_lagrangeCoeffConstant B)
  rintro z (hz | hz)
  · obtain ⟨c, ij, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    refine ((hD c).charpoly_coeff_place_le ((Nat.mul_le_mul_right D hn).trans hB) ij.1 ij.2).trans ?_
    have h1 : max 1 (η.matrixHeight v B (u c)) ≤ M := max_le hM (hu c)
    have h2 : max 1 (η.matrixHeight v B (u c)) ^ η.degree3 ≤ M ^ (n + Fintype.card κ * N) :=
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) h1 _).trans (pow_le_pow_right₀ hM (by omega))
    have h3 : (2 : ℝ) ^ η.degree3 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    gcongr
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    have hsum : ∑ c, (γ c : ℕ) ≤ Fintype.card κ * N := by
      calc ∑ c, (γ c : ℕ) ≤ ∑ _c : κ, N := Finset.sum_le_sum fun c _ => (γ c).isLt.le
        _ = Fintype.card κ * N := by simp
    have hb : η.HasPoleBound2 B (∏ c, u c ^ (γ c : ℕ)) :=
      (Frame.degree_bound_prod_pow hD _).mono ((Nat.mul_le_mul_right D hsum).trans hB')
    have hs : η.matrixHeight v B (∏ c, u c ^ (γ c : ℕ)) ≤ M ^ (n + Fintype.card κ * N) := by
      refine (Frame.matrixHeight_prod_le _ _).trans ?_
      simp only [Frame.matrixHeight_pow]
      calc ∏ c, η.matrixHeight v B (u c) ^ (γ c : ℕ) ≤ ∏ c, M ^ (γ c : ℕ) := by
            gcongr
            all_goals first | exact hu _ | exact Frame.matrixHeight_nonneg (η := η) (v := v) (B := B) _ |
              exact fun c _ => pow_nonneg (Frame.matrixHeight_nonneg (η := η) (v := v) (B := B) _) _
        _ = M ^ (∑ c, (γ c : ℕ)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ M ^ (n + Fintype.card κ * N) := pow_le_pow_right₀ hM (by omega)
    have hdeg : (η.degree3 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn.trans Nat.lt_two_pow_self.le
    refine (hb.trace_coeff_place_le i).trans ?_
    gcongr
    exact Frame.matrixHeight_nonneg _

end ArithmeticCore.FrobeniusProjectiveFiltration
