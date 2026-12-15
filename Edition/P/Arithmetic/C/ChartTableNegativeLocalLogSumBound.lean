/- Reading edition
For valid line-class charts and chart-pair tables with bounded sizes and local bounds at
every place, the negative weighted sum of local logarithms of the convolved values is
below J/b.
-/

module
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.N.NegativeLogSumBoundByLiftingPolynomials
public import P.Arithmetic.A.ArithmeticAndChartPairLifts
public import P.Arithmetic.S.ScaledChartAndLineClassLifts
public import P.Arithmetic.C.ChartTableCoefficientCardinalities
public import P.Arithmetic.S.SizeBoundsForSelectiveStacks
public import P.Arithmetic.C.ChartValidityStageTransfer
public import P.Arithmetic.P.PolynomialSizeBoundsUnderTrivialSize
public import P.Arithmetic.L.LineClassChartFilteredCommonMultiple
public import P.Arithmetic.F.FilteredCommonMultiplesForChartPairs

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.HeightElimination (onePlusLogAbsDiscriminant)

variable {Γ : ℕ → ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} {b : ℕ} {s : WeightedBasisSetup} {ψ φ : Type} [Finite ψ]
  [Finite φ]

theorem LineClassChart.negative_local_log_sum_lt (hΓ : IsWittGluingLogBound Γ) (hb : 0 < b) (hd : finrank ℚ F ≤ b) (hIndexJ : 1 ≤ J)
    (hs : s.PolynomialSizeBound b) (hφ : Nat.card φ ≤ b) {c : LineClassSelection s φ} (hc : c.PolynomialSizeBound b) {t : LineClassChart s φ F}
    (ht : t.Valid2 c) (hIndexWeightEq : t.PolynomialSizeBound (trivialSize F) b)
    (hsFamily : ∀ f, ∀ z ∈ t.selectiveStack c f, (scaledHeightSize F J).size z ≤ b) (hMult : ∀ f, (scaledHeightSize F J).size (t.convolveMatrix c f) ≤ b)
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : onePlusLogAbsDiscriminant F ≤ J / jump2^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.selectiveStack c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.selectiveStack c (u v), v z ≤ Real.exp (J / jump2^[3] Γ b)) :
    negativeLocalLogSum (t.convolveMatrix c) u w < J / b := by
  have hG : Good Γ := hΓ.1
  have hJump : (jump2 Γ b : ℝ) ≤ (jump2^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.le_jump_iterate_of_le_count (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < jump2 Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.jump2.lowerTail b))
  have hbAux4 : J / (jump2^[3] Γ b : ℕ) ≤ J / jump2 Γ b := div_le_div_of_nonneg_left (by linarith) hpos hJump
  obtain ⟨W, hW, hreach⟩ := hIndexWeightEq.exists_small_lifting_set hG (i := 0) hs hφ
  refine negative_log_sum_lt_of_liftable hΓ (i := 100) hb (hG.of_le2 100 hd) hIndexJ (hG.of_le2 100 hφ)
    (hW.trans (by exact_mod_cast hG.iterate_growth_le_tower (by norm_num) le_rfl))
    (fun f => (hIndexWeightEq.selective_stack_encard_le hG (i := 0) hs c f).trans (by exact_mod_cast hG.iterate_growth_le_tower (by norm_num) le_rfl))
    (fun f z hz => hG.of_le2 100 (hsFamily f z hz)) (fun f => hG.of_le2 100 (hMult f))
    (fun f => (ht.distinguished_factor_is_unit f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans hbAux4) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 hbAux4)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have htZeroSize : t₀.PolynomialSizeBound ν (Γ^[5] b) := ht₀.mono (hG.iterate_growth_le_tower (by omega) le_rfl)
  have hsSize : s.PolynomialSizeBound (Γ^[5] b) := hs.mono (hG.of_le2 5 le_rfl)
  have hBadCard4 : c.PolynomialSizeBound (Γ^[5] b) := hc.mono (hG.of_le2 5 le_rfl)
  refine ⟨t₀.selectiveStack c, t₀.convolveMatrix c, fun f => by rw [← heq, LineClassChart.constraint_coeffs_map],
    fun f => by rw [← heq, LineClassChart.distinguished_factor_map], fun f z hz => hG.up (htZeroSize.selectiveStack_size_le hG c f z hz) (by omega),
    fun f => hG.up (htZeroSize.size_convolve_matrix_le hG c f) (by omega), fun A _ π hK => ?_⟩
  have hSmooth : (t₀.filtrationRingMap π).Valid2 c :=
    BoundedKernelInclusion.line_class_chart_valid_of_stage hG (i := 5) (hK.dropUnit hG (by omega)) hsSize hBadCard4 htZeroSize (heq ▸ ht)
  have hCommon3 := (hSmooth.has_filtered_common_multiple hG (i := 5) hsSize hBadCard4 (htZeroSize.map_trivial_size π)).mono
    (hG.iterate_growth_le_tower (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.filtrationRingMap π).selectiveStack c = fun f => π '' t₀.selectiveStack c f := funext fun f => by rw [LineClassChart.constraint_coeffs_map]
  have e₂ : (t₀.filtrationRingMap π).convolveMatrix c = fun f => π (t₀.convolveMatrix c f) := funext fun f => by rw [LineClassChart.distinguished_factor_map]
  rwa [e₁, e₂] at hCommon3

theorem ChartPairTables.negative_local_log_sum_lt (hΓ : IsWittGluingLogBound Γ) (hT : ChartTreeHypotheses) (hb : 0 < b) (hd : finrank ℚ F ≤ b)
    (hIndexJ : 1 ≤ J) (hs : s.PolynomialSizeBound b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : ChartPairSelection s ψ φ} (hc : c.PolynomialSizeBound b)
    {t : ChartPairTables s ψ φ F} (ht : t.Valid2 c) (hIndexWeightEq : t.PolynomialSizeBound (trivialSize F) b)
    (hsFamily : ∀ f, ∀ z ∈ t.selectiveStack c f, (scaledHeightSize F J).size z ≤ b) (hMult : ∀ f, (scaledHeightSize F J).size (t.convolveMatrix c f) ≤ b)
    (u : InfinitePlace F → ψ ⊕ φ) (w : FinitePlace F → ψ ⊕ φ) (hD : onePlusLogAbsDiscriminant F ≤ J / jump2^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.selectiveStack c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.selectiveStack c (u v), v z ≤ Real.exp (J / jump2^[3] Γ b)) :
    negativeLocalLogSum (t.convolveMatrix c) u w < J / b := by
  have hG : Good Γ := hΓ.1
  have hJump : (jump2 Γ b : ℝ) ≤ (jump2^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.le_jump_iterate_of_le_count (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < jump2 Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.jump2.lowerTail b))
  have hbAux4 : J / (jump2^[3] Γ b : ℕ) ≤ J / jump2 Γ b := div_le_div_of_nonneg_left (by linarith) hpos hJump
  obtain ⟨W, hW, hreach⟩ := hIndexWeightEq.exists_small_lifting_set hG (i := 0) hs hψ hφ
  refine negative_log_sum_lt_of_liftable hΓ (i := 100) hb (hG.of_le2 100 hd) hIndexJ (hG.up (hG.natCard_sum_le_iterate (i := 0) hψ hφ) (by omega))
    (hW.trans (by exact_mod_cast hG.iterate_growth_le_tower (by norm_num) le_rfl))
    (fun f => (hIndexWeightEq.selective_stack_encard_le hG (i := 0) hs hc f).trans (by exact_mod_cast hG.iterate_growth_le_tower (by norm_num) le_rfl))
    (fun f z hz => hG.of_le2 100 (hsFamily f z hz)) (fun f => hG.of_le2 100 (hMult f))
    (fun f => (ht.distinguished_factor_is_unit f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans hbAux4) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 hbAux4)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have htZeroSize : t₀.PolynomialSizeBound ν (Γ^[5] b) := ht₀.mono (hG.iterate_growth_le_tower (by omega) le_rfl)
  have hsSize : s.PolynomialSizeBound (Γ^[5] b) := hs.mono (hG.of_le2 5 le_rfl)
  have hBadCard4 : c.PolynomialSizeBound (Γ^[5] b) := hc.mono (hG.of_le2 5 le_rfl)
  refine ⟨t₀.selectiveStack c, t₀.convolveMatrix c, fun f => by rw [← heq, ChartPairTables.constraint_coeffs_map],
    fun f => by rw [← heq, ChartPairTables.distinguished_factor_map], fun f z hz => hG.up (htZeroSize.selectiveStack_size_le hG hsSize hBadCard4 f z hz) (by omega),
    fun f => hG.up (htZeroSize.size_convolve_matrix_le hG c f) (by omega), fun A _ π hK => ?_⟩
  have hSmooth : (t₀.filtrationRingMap π).Valid2 c :=
    BoundedKernelInclusion.chart_pair_tables_valid_of_stage hG (i := 5) (hK.dropUnit hG (by omega)) hsSize hBadCard4 htZeroSize (heq ▸ ht)
  have hCommon3 := (hSmooth.has_filtered_common_multiple hG (i := 5) hT hsSize hBadCard4 (htZeroSize.map_trivial_size π)).mono
    (hG.iterate_growth_le_tower (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.filtrationRingMap π).selectiveStack c = fun f => π '' t₀.selectiveStack c f := funext fun f => by rw [ChartPairTables.constraint_coeffs_map]
  have e₂ : (t₀.filtrationRingMap π).convolveMatrix c = fun f => π (t₀.convolveMatrix c f) := funext fun f => by rw [ChartPairTables.distinguished_factor_map]
  rwa [e₁, e₂] at hCommon3

end ArithmeticCore.FrobeniusProjectiveFiltration
