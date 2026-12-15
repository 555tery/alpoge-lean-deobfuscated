/- Reading edition
Derives an S-unit bound with constant |A| + 5 from a height–conductor estimate by
considering the product of a coefficient and a unit.
-/

module
public import P.Consequences.U.UniformAbcDiophantineConsequences
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport
public import P.Consequences.L.LogarithmicRadicalValuationBounds

@[expose] public section

namespace ArithmeticResults

open NumberField IsDedekindDomain Module Polynomial StatementData

theorem s_unit_bound_of_height_conductor : SUnitBoundOfHeightConductor := by
  classical
  intro d A hA F _ _ hd S a b u v ha hb hu hWitness huv
  set w := a * u with hw
  have hw0 : w ≠ 0 := mul_ne_zero ha hu.1
  have hw1 : w - 1 = -(b * v) := by rw [hw]; linear_combination huv
  have hYw : w ≠ 1 := by
    intro h
    have : -(b * v) = 0 := by rw [← hw1, h, sub_self]
    exact mul_ne_zero hb hWitness.1 (neg_eq_zero.mp this)
  have det_unit_and_eq_inv_mul_vec {x : F} (hx : x ≠ 0) {p : HeightOneSpectrum (𝓞 F)} (hp : p ∉ valuationSupport x) :
      p.valuation F x = 1 := by
    by_contra h
    exact hp ((mem_valuationSupport_iff hx).mpr h)
  set T := S ∪ valuationSupport a ∪ valuationSupport b
  have hT : ∀ p ∉ T, p.valuation F w = 1 ∧ p.valuation F (w - 1) = 1 := by
    intro p hp
    simp only [T, Finset.mem_union, not_or] at hp
    obtain ⟨⟨hpS, hpa⟩, hpb⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [hw, map_mul, det_unit_and_eq_inv_mul_vec ha hpa, hu.2 p hpS, one_mul]
    · rw [hw1, Valuation.map_neg, map_mul, det_unit_and_eq_inv_mul_vec hb hpb, hWitness.2 p hpS, one_mul]
  have hRadicalLe2 : logarithmicRadical2 w ≤ normalizedLogNormSum S + 2 * ht a + 2 * ht b := by
    calc logarithmicRadical2 w ≤ normalizedLogNormSum T := radical_le_of_units_outside T hT
      _ ≤ normalizedLogNormSum (S ∪ valuationSupport a) + normalizedLogNormSum (valuationSupport b) :=
          normalized_log_norm_union_le _ _
      _ ≤ normalizedLogNormSum S + normalizedLogNormSum (valuationSupport a) + normalizedLogNormSum (valuationSupport b) := by
          gcongr; exact normalized_log_norm_union_le _ _
      _ ≤ normalizedLogNormSum S + 2 * ht a + 2 * ht b := by
          gcongr
          · exact support_log_norm_le_twice_ht a
          · exact support_log_norm_le_twice_ht b
  have habc := hA F hd w hw0 hYw
  have hu_le : ht u ≤ ht w + ht a := by
    have : u = w / a := by rw [hw]; field_simp
    rw [this]; exact ht_div_le w a
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hEval17 := ht_nonneg a
  have hEvalZero28 := ht_nonneg b
  have hZeroMem := normalized_log_norm_nonneg S
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hAbsA := abs_nonneg A
  nlinarith [mul_nonneg hAbsA hEval17, mul_nonneg hAbsA hEvalZero28, mul_nonneg hAbsA hZeroMem]

end ArithmeticResults
