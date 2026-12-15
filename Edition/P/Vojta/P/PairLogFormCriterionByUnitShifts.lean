/- Reading edition
Replaces regular entries by units with identical derivatives and factors Jacobian
determinants to convert local determinant expansions into the pair’s logarithmic form
condition.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open StatementData

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.chart2 b)}

private lemma regularAt_one : P.RegularAt2 b q 1 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simp⟩

private lemma regular_at_mul {y y' : P.K} (h : P.RegularAt2 b q y) (h' : P.RegularAt2 b q y') :
    P.RegularAt2 b q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', hValBound12⟩ := h'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have hmem := (P.chart2 b).mul_mem hsy hValBound12
  convert hmem using 1
  push_cast
  ring

private lemma regular_at_prod {ι : Type} [Fintype ι] {y : ι → P.K}
    (h : ∀ i, P.RegularAt2 b q (y i)) : P.RegularAt2 b q (∏ i, y i) :=
  Finset.prod_induction _ _ (fun _ _ => regular_at_mul) regularAt_one fun i _ => h i

private lemma exists_unit_with_same_derivatives {z : P.K} (hz : P.RegularAt2 b q z) :
    ∃ u, P.UnitOff2 b q u ∧ P.RegularAt2 b q u ∧ ∀ j, P.shiftDerivation j z = P.shiftDerivation j u := by
  obtain ⟨s, hs, hAtomCount2⟩ := hz
  set a : P.chart2 b := ⟨s * z, hAtomCount2⟩ with haDef
  have ha : (a : P.K) = s * z := rfl
  by_cases haq : a ∈ q.asIdeal
  · have has_transfer : a + s ∉ q.asIdeal := fun h => hs (by simpa using q.asIdeal.sub_mem h haq)
    have hsu : (s : P.K) * (z + 1) = ((a + s : P.chart2 b) : P.K) := by
      rw [Subalgebra.coe_add, ha]
      ring
    have hNonzero : z + 1 ≠ 0 := by
      intro h0
      have h1 : (a + s : P.chart2 b) = 0 := Subtype.ext (by rw [← hsu, h0, mul_zero]; rfl)
      exact has_transfer (h1 ▸ q.asIdeal.zero_mem)
    have hreg : P.RegularAt2 b q (z + 1) := ⟨s, hs, hsu ▸ (a + s).2⟩
    have hinv : P.RegularAt2 b q (z + 1)⁻¹ := by
      refine ⟨a + s, has_transfer, ?_⟩
      rw [← hsu, mul_inv_cancel_right₀ hNonzero]
      exact s.2
    refine ⟨z + 1, ⟨hNonzero, fun _ => ⟨0, ?_, ?_⟩⟩, hreg, fun j => ?_⟩
    · rwa [pow_zero, one_mul]
    · rwa [pow_zero, one_mul]
    · rw [map_add, Derivation.map_one_eq_zero, add_zero]
  · have hNonzero : z ≠ 0 := by
      rintro rfl
      exact haq (by
        have h0 : a = 0 := Subtype.ext (by rw [ha, mul_zero]; rfl)
        exact h0 ▸ q.asIdeal.zero_mem)
    have hinv : P.RegularAt2 b q z⁻¹ := by
      refine ⟨a, haq, ?_⟩
      rw [ha, mul_inv_cancel_right₀ hNonzero]
      exact s.2
    refine ⟨z, ⟨hNonzero, fun _ => ⟨0, ?_, ?_⟩⟩, ⟨s, hs, hAtomCount2⟩, fun _ => rfl⟩
    · rw [pow_zero, one_mul]
      exact ⟨s, hs, hAtomCount2⟩
    · rwa [pow_zero, one_mul]

private lemma jacobian_det_eq_prod_mul_logJacobian (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    (Matrix.of fun i j => P.shiftDerivation j (u i)).det = (∏ i, u i) * P.logJacobian2 u := by
  rw [Pair.logJacobian2, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.diagonal_mul, mul_div_cancel₀ _ (hu i)]

theorem pair_log_form_criterion : PairLogFormCriterion := by
  intro P m f hf b q
  obtain ⟨t, c, z, hc, hz, hfz⟩ := hf b q
  choose u hu hreg hDerivative using fun a e i => exists_unit_with_same_derivatives (hz a e i)
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u,
    fun a => regular_at_mul (hc a) (regular_at_prod fun e => regular_at_prod fun i => hreg a e i),
    hu, ?_⟩
  rw [pow_zero, div_one, hfz]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [hDerivative]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e _ =>
    jacobian_det_eq_prod_mul_logJacobian (u a e) fun i => (hu a e i).1

end ArithmeticCore.V.SchemeSetting2
