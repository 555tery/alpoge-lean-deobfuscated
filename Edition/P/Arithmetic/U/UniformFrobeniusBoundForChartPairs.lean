/- Reading edition
Derives a uniform Frobenius bound for the selected entries and convolution matrix of valid
chart pair tables with finite label sets under chart tree hypotheses.
-/

module
public import P.Arithmetic.F.FrobeniusEntriesInEvaluatedFiltration
public import P.Arithmetic.U.UniformWittFiltrationRepresentatives

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module
    ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem ChartPairTables.Valid2.has_uniform_frobenius_bound {s : WeightedBasisSetup} {ψ φ A : Type} [Finite ψ] [Finite φ] [CommRing A]
    {t : ChartPairTables s ψ φ A} {c : ChartPairSelection s ψ φ} (h : t.Valid2 c) (hT : ChartTreeHypotheses) :
    hasUniformFrobeniusBound (t.selectiveStack c) (t.convolveMatrix c) := by
  classical
  have hP : ∀ f, ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : WeightedBasisIndex s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ weightedLevel p ((t.pair f).selectiveStack t.base (c.first f) c.power) (k * p), ∀ (x : WittPoint p A)
        (C : WittChartRealization t.base x), C.basisPairing i j m = r x := fun f =>
            (h.pair f).exists_homogeneous_chart_numerator c.power_pos
  choose hCompat8 hkLe4 using hP
  obtain ⟨transpose_killing_mul, hkLeT⟩ := h.exists_pivot_entry_factor hT
  let _ : Fintype ψ := Fintype.ofFinite ψ
  have hg := s.σ.two_le
  refine ⟨max s.σ.chartDegree2 (max (4 * (8 * s.σ.g - 8) + 2) (max transpose_killing_mul (Finset.univ.sup hCompat8 + 1))), ?_⟩
  intro p _ hp x₀
  have hpd : s.σ.chartDegree2 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp
  have hpT : transpose_killing_mul < p := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  have hpP : Finset.univ.sup hCompat8 + 1 < p :=
    lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  set K := max s.σ.chartDegree2 (max (4 * (8 * s.σ.g - 8) + 2) (max transpose_killing_mul (Finset.univ.sup hCompat8 + 1))) with hK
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
      have hf : hCompat8 f ≤ Finset.univ.sup hCompat8 := Finset.le_sup (Finset.mem_univ f)
      have hk : hCompat8 f + 1 ≤ K := by
        rw [hK]
        exact (Nat.add_le_add_right hf 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      calc p * 1 + hCompat8 f * p = (hCompat8 f + 1) * p := by ring
        _ ≤ K * p := Nat.mul_le_mul_right p hk
    · rw [show t.convolveMatrix c (.inl f) = t.base.invU from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.invU t.base.U, h.base.mulInvU, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := hkLeT p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    have hk : transpose_killing_mul ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨r, weighted_level_mono subset_rfl (Nat.mul_le_mul_right p hk) hr, hrx⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
