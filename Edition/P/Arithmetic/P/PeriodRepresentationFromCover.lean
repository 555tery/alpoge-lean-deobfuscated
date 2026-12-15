/- Reading edition
Proves that a finite family covering all period coordinates, coordinate ratios and their
shifts by one yields the required period representation of the given functions.
-/

module
public import P.Arithmetic.U.UnitTranscendenceBasisSelection
public import P.Arithmetic.C.ChartValuationUnits

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

theorem representation_of_covering_family {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : importedCharts.PeriodRepresentation P m k f)
    {t : ℕ} (u : Fin t → P.K) (hcov : ∀ p a l i, ∃ j, u j = 𝒞.u p a l i)
    (hRatios : ∀ i b, (∃ j, u j = P.x i / P.x b) ∧ ∃ j, u j = 1 + P.x i / P.x b) :
    IsGaussianWitness P m k u f := by
  classical
  intro O b hQ hb
  obtain ⟨p, hpb, hps⟩ := exists_chart_point_unit_section 𝒞 O b hQ hb
  subst hpb
  set b := 𝒞.chart2 p
  let hValOne6 : Prop := ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  let Q : (Fin P.n → Fin t) → Prop := fun I =>
    P.logJacobian2 (u ∘ I) ≠ 0 ∧ (hValOne6 → ∀ l, O.valuation (u (I l)) = 1)
  obtain ⟨S, e, hSNe, hSApply⟩ := exists_unit_basis_logJacobian_ne_zero P O b hb
  choose j₁ hj₁ using fun i => (hRatios i b).1
  choose j₂ hj₂ using fun i => (hRatios i b).2
  set I₀ : Fin P.n → Fin t := fun l => if e l then j₂ (S l) else j₁ (S l)
  have hI₀ : u ∘ I₀ = fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b := by
    funext l
    simp only [Function.comp_apply, I₀]
    split_ifs
    · exact hj₂ _
    · exact hj₁ _
  have hQ3 : Q I₀ := by
    refine ⟨hI₀ ▸ hSNe, fun _ l => ?_⟩
    have := congrFun hI₀ l
    simp only [Function.comp_apply] at this
    rw [this]
    exact hSApply l
  obtain ⟨I, hIQ, hISpec2⟩ := Finset.exists_max_image (Finset.univ.filter Q)
    (fun I => O.valuation (P.logJacobian2 (u ∘ I))) ⟨I₀, by simp [hQ3]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIQ hISpec2
  set J := P.logJacobian2 (u ∘ I)
  have hJNonneg : J ≠ 0 := hIQ.1
  have hs0 : importedCharts.chartEval2 P b (𝒞.s p) ≠ 0 := by
    intro h
    rw [h, map_zero] at hps
    exact zero_ne_one hps
  refine ⟨I, hJNonneg, fun i => ?_, hIQ.2⟩
  have hDivBound : ∀ a l, P.logJacobian2 (𝒞.u p a l) / J ∈ O := by
    intro a l
    by_cases hL : P.logJacobian2 (𝒞.u p a l) = 0
    · rw [hL, zero_div]
      exact O.zero_mem
    choose I' hI' using hcov p a l
    have hcomp : u ∘ I' = 𝒞.u p a l := funext hI'
    have hQ' : Q I' := by
      refine ⟨hcomp ▸ hL, fun ⟨j, hj⟩ l' => ?_⟩
      rw [hI']
      exact period_coord_valuation_eq_one 𝒞 O p hb hps j hj a l l'
    have hle := hISpec2 I' hQ'
    rw [hcomp] at hle
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hle zero_le
  have hExp := 𝒞.expand p i
  have hf : f i / P.x b ^ k =
      (importedCharts.chartEval2 P b (𝒞.s p))⁻¹ *
        ∑ a, importedCharts.chartEval2 P b (𝒞.c p i a) * ∏ l, P.logJacobian2 (𝒞.u p a l) := by
    rw [← hExp, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have hAux : f i / (P.x b ^ k * J ^ m) = (importedCharts.chartEval2 P b (𝒞.s p))⁻¹ *
      ∑ a, importedCharts.chartEval2 P b (𝒞.c p i a) * ∏ l, (P.logJacobian2 (𝒞.u p a l) / J) := by
    rw [← div_div, hf, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_div_assoc]
  rw [hAux]
  refine mul_mem ?_
    (sum_mem fun a _ => mul_mem (chart_eval_mem_valuation_subring P O b hb _) (prod_mem fun l _ => hDivBound a l))
  rw [← O.valuation_le_one_iff, map_inv₀, hps, inv_one]

end ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
