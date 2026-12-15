/- Reading edition
Shows chart evaluations are multiplicative and integral for a valuation ring, and that
some chart point has unit section value, forcing all associated period coordinates to be
units.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

private theorem valuation_eq_one_of_mem_of_inv_mem14 {K : Type} [Field K] (O : ValuationSubring K) {x : K}
    (hx : x ≠ 0) (h₁ : x ∈ O) (h₂ : x⁻¹ ∈ O) : O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, h₁⟩).1 <|
    isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, h₂⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩

private theorem chart_eval_mul2 (P : Pair) (b : Fin (P.M + 1)) (p q : MvPolynomial (Fin (P.M + 1)) ℤ) :
    importedCharts.chartEval2 P b (p * q) = importedCharts.chartEval2 P b p * importedCharts.chartEval2 P b q := by
  simp only [importedCharts.chartEval2, map_mul]

theorem chart_eval_mem_valuation_subring (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hb : ∀ i, P.x i / P.x b ∈ O) (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    importedCharts.chartEval2 P b p ∈ O := by
  unfold importedCharts.chartEval2
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hb i)

theorem exists_chart_point_unit_section {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : importedCharts.PeriodRepresentation P m k f)
    (O : ValuationSubring P.K) (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O)
    (hb : ∀ i, P.x i / P.x b ∈ O) :
    ∃ p, 𝒞.chart2 p = b ∧ O.valuation (importedCharts.chartEval2 P b (𝒞.s p)) = 1 := by
  have hden : O.valuation (𝒞.den : P.K) = 1 := by
    refine valuation_eq_one_of_mem_of_inv_mem14 O (Nat.cast_ne_zero.2 𝒞.den_pos.ne') (by simp) ?_
    simpa using hQ (𝒞.den : ℚ)⁻¹
  by_contra h
  simp only [not_exists, not_and] at h
  have hlt : O.valuation (∑ t with 𝒞.chart2 t = b, importedCharts.chartEval2 P b (𝒞.r t * 𝒞.s t)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun t ht => ?_
    have hct : 𝒞.chart2 t = b := (Finset.mem_filter.1 ht).2
    rw [chart_eval_mul2, map_mul]
    have hs : O.valuation (importedCharts.chartEval2 P b (𝒞.s t)) < 1 :=
      lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (chart_eval_mem_valuation_subring P O b hb _)) (h t hct)
    calc O.valuation (importedCharts.chartEval2 P b (𝒞.r t)) * O.valuation (importedCharts.chartEval2 P b (𝒞.s t))
        ≤ 1 * O.valuation (importedCharts.chartEval2 P b (𝒞.s t)) :=
          by gcongr; exact (O.valuation_le_one_iff _).2 (chart_eval_mem_valuation_subring P O b hb _)
      _ < 1 := by rwa [one_mul]
  rw [𝒞.partition b, hden] at hlt
  exact lt_irrefl _ hlt

theorem period_coord_valuation_eq_one {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (𝒞 : importedCharts.PeriodRepresentation P m k f)
    (O : ValuationSubring P.K) (p : Fin 𝒞.hPair6) (hb : ∀ i, P.x i / P.x (𝒞.chart2 p) ∈ O)
    (hs : O.valuation (importedCharts.chartEval2 P (𝒞.chart2 p) (𝒞.s p)) = 1) (j : Fin P.r)
    (hj : O.valuation (aeval (fun i => P.x i / P.x (𝒞.chart2 p)) (P.g j)) = 1) (a : Fin 𝒞.pairing_radical_bound)
    (l : Fin m)
    (i : Fin P.n) : O.valuation (𝒞.u p a l i) = 1 := by
  obtain ⟨hu, hunit⟩ := 𝒞.unit p a l i
  obtain ⟨n, q, q', h₁, h₂⟩ := hunit j
  have hw : O.valuation (importedCharts.chartEval2 P (𝒞.chart2 p) (𝒞.s p * P.g j ^ n)) = 1 := by
    rw [chart_eval_mul2, map_mul, hs, one_mul]
    simp only [importedCharts.chartEval2, map_pow]
    rw [hj, one_pow]
  have key : ∀ y : P.K,
      O.valuation (importedCharts.chartEval2 P (𝒞.chart2 p) (𝒞.s p * P.g j ^ n) * y) ≤ 1 → y ∈ O := by
    intro y hy
    rw [map_mul, hw, one_mul] at hy
    exact (O.valuation_le_one_iff y).1 hy
  refine valuation_eq_one_of_mem_of_inv_mem14 O hu (key _ ?_) (key _ ?_)
  · rw [h₁]; exact (O.valuation_le_one_iff _).2 (chart_eval_mem_valuation_subring P O _ hb q)
  · rw [h₂]; exact (O.valuation_le_one_iff _).2 (chart_eval_mem_valuation_subring P O _ hb q')

end ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
