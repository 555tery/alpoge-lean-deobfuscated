/- Reading edition
Combines validity, chart tree hypotheses and polynomial size bounds to obtain a filtered
common multiple for chart pair selections after sixty additional growth iterations.
-/

module
public import P.Arithmetic.W.WittBasisPairingFiltration
public import P.Arithmetic.W.WittPairingFiltrationBounds
public import P.Arithmetic.F.FilteredWittGluingCriterion
public import P.Arithmetic.U.UniformFrobeniusBoundForChartPairs

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module
    ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo ArithmeticCore.V.Vojta
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem ChartPairTables.Valid2.has_filtered_common_multiple {s : WeightedBasisSetup} {ψ φ A : Type} [CommRing A]
    {t : ChartPairTables s ψ φ A}
    {c : ChartPairSelection s ψ φ} {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} (h : t.Valid2 c) (hT : ChartTreeHypotheses)
    (hs : s.PolynomialSizeBound (G^[i] b)) (hc : c.PolynomialSizeBound (G^[i] b)) (hIndexWeightEq :
        t.PolynomialSizeBound (trivialSize A) (G^[i] b)) :
    HasFilteredCommonMultiple (G^[i + 60] b) (t.selectiveStack c) (t.convolveMatrix c) := by
  classical
  have hP : ∀ f, ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : WeightedBasisIndex s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∃ r ∈ weightedLevel p ((t.pair f).selectiveStack t.base (c.first f) c.power) (k * p),
        ∀ (x : WittPoint p A) (C : WittChartRealization t.base x), C.basisPairing j j' m = r x := fun f =>
    (h.pair f).exists_bounded_witt_pairing_element hG c.power_pos hc.power hs hIndexWeightEq.base (hIndexWeightEq.pair f)
  choose hCompat8 hPBound8 hkLe4 using hP
  obtain ⟨transpose_killing_mul, hTBound7, hkLeT⟩ := h.pivot_pairing_eq_pow_mul_filtered hG hT hs hc hIndexWeightEq
  have hg := s.σ.two_le
  have hPairwise : s.σ.chartDegree2 ≤ G^[i + 60] b := hG.up (hs.model.plane_degree_le_iterate hG) (by omega)
  have hKReal : 4 * (8 * s.σ.g - 8) + 2 ≤ G^[i + 60] b := by
    have e1 : 4 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
      hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num))
          (eight_genus_sub_eight_le_iterate hG hs.model.genus2)
    have e2 : 2 ≤ G^[i + 4] b := hG.le_iterate_add_two_of_le_thousand2 (i := i + 2) (by norm_num)
    exact hG.up (hG.val_add_le e1 e2) (by omega)
  have hKT : transpose_killing_mul ≤ G^[i + 60] b := hG.up hTBound7 (by omega)
  have hKP : ∀ f, hCompat8 f + 1 ≤ G^[i + 60] b := fun f => hG.up (hG.add_one_le_iterate_succ (hPBound8 f)) (by omega)
  intro p _ hp x₀
  have hpd : s.σ.chartDegree2 < p := lt_of_le_of_lt hPairwise hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt hKReal hp
  have hpT : transpose_killing_mul < p := lt_of_le_of_lt hKT hp
  obtain ⟨m, j, h1, h2, h3, h4⟩ :=
    exists_split_indices (n := 4 * (8 * s.σ.g - 8)) (p := p) (by omega) (by omega)
  let w : PluricanonicalIndex s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  let C : ∀ x : WittPoint p A, WittChartRealization t.base x := fun x => Classical.choice (h.base.exists_witt_chart_realization hpd x)
  obtain ⟨a, ha⟩ := (C x₀).exists_basisPairing_ne_zero h.base c.pivotIndex2 w (m := m) h1 h2
  refine ⟨fun x => (C x).basisPairing c.pivotIndex2 ⟨w, a⟩ m, ha, ?_⟩
  rintro (f | f)
  · obtain ⟨r, hr, hrx⟩ := hkLe4 f p c.pivotIndex2 ⟨w, a⟩ m h2
    refine ⟨residueEvaluation p t.base.U ^ p * r, ?_, ?_⟩
    · have hU : t.base.U ∈ t.selectiveStack c (.inl f) := Set.mem_insert _ _
      have hmem := mul_mem_weighted_level (pow_mem_weighted_level (liftToZero_mem_evaluatedFiltration (p := p) hU) p) hr
      refine weighted_level_mono subset_rfl ?_ hmem
      calc p * 1 + hCompat8 f * p = (hCompat8 f + 1) * p := by ring
        _ ≤ G^[i + 60] b * p := Nat.mul_le_mul_right          p (hKP f)
    · rw [show t.convolveMatrix c (.inl f) = t.base.invU from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.invU t.base.U, h.base.mulInvU, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := hkLeT p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    exact ⟨r, weighted_level_mono subset_rfl (Nat.mul_le_mul_right p hKT) hr, hrx⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
