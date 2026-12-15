/- Reading edition
Combines place restriction, residue characteristic and ramification estimates to bound
residue ratios at finite places with a globally controlled exponential factor.
-/

import P.Arithmetic.P.PlaceCostMinorFramework

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module ArithmeticCore.One ArithmeticCore.NumberFields
open StatementData (ht logarithmicRadical2)

namespace ResidueRatioBoundAssembly

theorem finitePlace_natCast_le_one4 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) : P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem place_mul_exp_order_eq_one {F : Type} [Field F] [NumberField F] (hPlace9 : PlaceNormFacts) (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(hPlace9 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast, zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')


theorem finitePlace_le_exp_mul_min {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (hPlace9 : PlaceNormFacts) (hRLeP : ResidueCharacteristicFacts) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧ (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (placeCostExponent d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, hQProperty, -, hQConclusion⟩ := hRLeP F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with hNDef4
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) hQConclusion
  set E : ℝ := Real.exp (e P * Real.log N) with hEDef6
  have hPiMulE : P (algebraMap k F π) * E = 1 := by
    rw [hEDef6, ← he]; exact place_mul_exp_order_eq_one hPlace9 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, hPiMulE, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have hDLtQ : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have hFactorialMap : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (finitePlace_natCast_le_one4 P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq hDLtQ hQProperty
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have hScaledMapLeOne : P (y * algebraMap k F π) * N ≤ P 1 :=
        (hPlace9 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at hScaledMapLeOne
      have hExp4 : Real.exp (placeCostExponent d x₀ e P) = E * N⁻¹ := by
        simp only [placeCostExponent, h, hc, and_self, ite_true]
        rw [← hNDef4, hEDef6, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [hExp4, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) = P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right hScaledMapLeOne (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have hExp4 : placeCostExponent d x₀ e P = e P * Real.log N := by
        simp only [placeCostExponent, h, hc, ite_true, ite_false]; ring
      rw [hExp4, ← hEDef6, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (finitePlace_natCast_le_one4 P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have hFactorPos : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have hExp4 : Real.exp (placeCostExponent d x₀ e P) = E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [placeCostExponent, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hFactorPos,
        Real.exp_log hpos, ← hNDef4, hEDef6]
      ring
    rw [hmax] at hA
    rw [hExp4, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end ResidueRatioBoundAssembly

open ResidueRatioBoundAssembly in
theorem residue_ratio_bound_assembly : ResidueRatioBoundAssembly := by
  intro hGridContraction hPlace9 hRLeP hAuxBound hScale hTS hLogLeS k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (hGridContraction k F (algebraMap k F)).1
  choose π hπ using (hGridContraction k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : IsUniformizerOrderFamily k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := hLogLeS k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, placeCostExponent d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := hScale k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (logarithmicRadical2 x₀ + logRootDiscriminant F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (logarithmicRadical2 x₀ + logRootDiscriminant F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' hWProperty hUProperty hc hsym
    have hw' : w' = w P := (hGridContraction k F (algebraMap k F)).2.1 P w' (w P) hWProperty (hw P)
    subst hw'
    have hPiNeZero : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := hAuxBound k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P) (hπ (w P)) hUProperty hc hsym
    exact finitePlace_le_exp_mul_min hPlace9 hRLeP d x₀ (residueRatio x₀ u) e P (π (w P)) ((map_ne_zero _).2 hPiNeZero) rfl hA hB

end ArithmeticCore.UniformExplicitBoundsForm
