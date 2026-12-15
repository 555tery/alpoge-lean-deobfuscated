/- Reading edition
Proves the counting bound for polynomials without local prime-power obstructions from the
parametric estimates. It sets a scale T as a power of four and compares reciprocals of
linear expressions in T.
-/

module
public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

private lemma one_le_secondConst (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) :
    1 ≤ powerFreeExistenceThreshold K d H k := by
  unfold powerFreeExistenceThreshold powerFreeIntervalThreshold univariateSquareTailThreshold
  omega

private lemma one_div_lt_one_div_two_mul {T : ℝ} (hT : 0 < T) :
    1 / (4 * T + 1) < 1 / (2 * T) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

open scoped Classical in
theorem local_condition_count_bound : DyadicExistenceFromCountAndDensity := by
  intro hLatticeNorm hAtOne K hK f hf H hH k hk hloc N hN
  set T : ℝ := 4 ^ (k * densityPrimeCutoff f.natDegree H) with hTDef
  have hT : 0 < T := by positivity
  have hN1 : 1 ≤ N := (one_le_secondConst K _ _ _).trans hN
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hbound := hLatticeNorm K hK f hf H hH k hk 0 (4 * 4 ^ (k * densityPrimeCutoff f.natDegree H)) N N
    hN (by simp) le_rfl
  have hc : 1 / (2 * T) ≤ powerFreeDensity2 f k := by
    have := hAtOne f hf H hH k hk hloc
    simpa [powerFreeDensityLowerBound, hTDef] using this
  have hb : ((4 * 4 ^ (k * densityPrimeCutoff f.natDegree H) : ℕ) : ℝ) + 1 = 4 * T + 1 := by
    push_cast [hTDef]; ring
  rw [hb] at hbound
  have hLow4 := (abs_le.mp hbound).1
  have hGapLe := one_div_lt_one_div_two_mul hT
  have hpos : (0 : ℝ) < powerFreeIntervalCount f k N N := by
    have h1 : (N : ℝ) / (4 * T + 1) = N * (1 / (4 * T + 1)) := by ring
    rw [h1] at hLow4
    nlinarith
  have hcard : 0 < powerFreeIntervalCount f k N N := by exact_mod_cast hpos
  unfold powerFreeIntervalCount at hcard
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  exact ⟨m, hm.1.1, by linarith [hm.1.2], hm.2⟩

end ArithmeticResults.PolynomialSieveBounds
