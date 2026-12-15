/- Reading edition
Bounds the polynomial size of canonical trace tables for scaled extended frame values in a
reduced basis family using six growth jumps.
-/

module
public import P.Arithmetic.B.BoundedRationalBasisRepresentations
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Arithmetic.A.ArithmeticTablePolynomialSizeBounds
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.C.CanonicalTraceTablesAndPlaceBounds
public import P.Arithmetic.C.ChartFrameRationalExpressionBoundsPart2
public import P.Arithmetic.C.ChartTraceAndCharacteristicBounds
public import P.Arithmetic.B.BoundedRationalExpressionArithmetic

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type}

theorem ReducedBasisFamily.PolynomialSizeBound.fourfoldDegree (hG : Good G) (hs : s.PolynomialSizeBound b) (hd :
    d ≤ b) {V : ReducedBasisFamily hT s d Ω}
    (hV : V.PolynomialSizeBound b) (o : Ω) (η : s.LineIndex) {sc : ExtendedBasisIndex s.σ.g → (V.X o).F}
    (hScaled8 : ∀ c, (scaledHeightSize (V.X o).F (V.J o)).size (sc c) ≤ b)
    {t : EquationTraceTable (ExtendedBasisIndex s.σ.g) s.traceExponentCount (V.X o).F}
    (ht : t.RepresentsEquationsAndTraces ((V.C o).eventual_base_mem η) fun c => sc c • (V.C o).extendedFrameValues (V.f o) η c) :
    t.PolynomialSizeBound (scaledHeightSize (V.X o).F (V.J o)) (jump2^[6] G b) := by
  have hH : Good (jump2^[5] G) := hG.jump_iterate_step_bounded 5
  have hC : (V.C o).ChartExpressionBounds (V.J o) ((jump2^[5] G)^[1] b) := by
    rw [Function.iterate_one]
    exact BoundedDatumFamily.PolynomialSizeBound.chart_frame_bounds_of_family hG hs hd hV.hProjModel o
  have h1 : b ≤ (jump2^[5] G)^[1] b := hH.of_le2 1 le_rfl
  have h12 : (jump2^[5] G)^[1] b ≤ (jump2^[5] G)^[12] b := hH.iterate_growth_le_tower (by norm_num) le_rfl
  have hL : ∀ c, (V.C o).HasBoundedChartExpression (V.J o) (s.lineChart η) ((jump2^[5] G)^[2] b)
      ((V.C o).extendedFrameValues (V.f o) η c) := fun c =>
    (ChartFrameData.ChartExpressionBounds.extendedFrameValues hG (hs.mono h1) hC (s.lineChart η) η (fun a =>
        (hV.basis o a).mono h1) c).mono
      (hG.le_succ_iterate_of_le_jump_level (k := 4) (l := 5) (i := 1) (by norm_num) le_rfl)
  have hu : ∀ c, (V.C o).HasBoundedChartExpression (V.J o) (s.lineChart η) ((jump2^[5] G)^[12] b)
      (sc c • (V.C o).extendedFrameValues (V.f o) η c) :=
    fun c => (HasBoundedRationalExpression2.smul hH (hL c) (hH.of_le2 2 (hScaled8 c))).up hH (by norm_num)
  have hreg : ∀ c, ((V.C o).eventual_base_mem η).IsIntegralOverParameter (sc c • (V.C o).extendedFrameValues (V.f o) η c) := fun c =>
    (((V.C o).extended_frame_values_bounded (fun i => (hV.basis o i).mem) η c).smul (sc c)).1
  have hCAux15 := hC.mono h12
  have hSumAux11 : s.PolynomialSizeBound ((jump2^[5] G)^[12] b) := hs.mono (h1.trans h12)
  have hκ : Nat.card (ExtendedBasisIndex s.σ.g) ≤ (jump2^[5] G)^[12] b :=
    hH.up (card_extended_basis_index_le_iterate hH (i := 0) hs.model.genus2) (by norm_num)
  have hT : s.traceExponentCount ≤ (jump2^[5] G)^[12] b :=
      hH.up (WeightedBasisSetup.PolynomialSizeBound.traceExponentCount_le_iterate hH (i := 0) hs) (by norm_num)
  refine ⟨fun c => ?_, fun γ => ?_⟩
  · rw [ht.eqn c]
    exact hG.le_next_jump_of_billion_iterates (k := 5) (n := 13) (by norm_num)
      (hG.le_succ_iterate_of_le_jump_level (k := 2) (l := 5) (i := 12) (by norm_num)
        (ChartFrameData.ChartExpressionBounds.char_poly_size_le_double_jump hG hSumAux11 hCAux15 η (hu c) (hreg c)))
  · rw [ht.trace γ]
    exact hG.le_next_jump_of_billion_iterates (k := 5) (n := 13) (by norm_num)
      (hG.le_succ_iterate_of_le_jump_level (k := 2) (l := 5) (i := 12) (by norm_num)
        (ChartFrameData.ChartExpressionBounds.trace_poly_prod_pow_size_le hG hCAux15 η hκ hu hreg (γ := fun c => (γ c : ℕ))
          fun c => (γ c).isLt.le.trans hT))

end ArithmeticCore.FrobeniusProjectiveFiltration
