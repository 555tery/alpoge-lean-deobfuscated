/- Reading edition
Combines prescribed valuations, a possible shift and denominator clearing to construct
auxiliary algebraic integers with explicit logarithmic house bounds in the left case.
-/

import P.Arithmetic.N.NumberFieldValuationToolkit

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

namespace FinitePlaceTripleReduction

variable {F : Type} [Field F] [NumberField F]

variable {x : F} {θ : ℝ} {a b : 𝓞 F} {r : ℕ} {f : RelationIndex3 r} {S : Finset (HeightOneSpectrum (𝓞 F))}
  {m y : HeightOneSpectrum (𝓞 F) → ℕ}

theorem sum_mass_le_twice_triple_height (hB : BoundedIntegralRepresentation x θ a b) {g : HeightOneSpectrum (𝓞 F) → ℕ}
    (hg : ∀ v ∈ S, g v ≤ 2 * primeMultiplicity2 v (a * b * (a + b))) :
    ∑ v ∈ S, (g v : ℝ) * mass2 v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have hLocalNonneg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass2 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have habc := log_abs_norm_span_le_degree_mul_log_house h0
  have hProdBound14 := (ArithmeticCore.NumberFields.CoordDual.log_house_product_and_norm_bounds F (a * b) (a + b)).1
  have hLogTwo3 := (ArithmeticCore.NumberFields.CoordDual.log_house_product_and_norm_bounds F a b).1
  obtain ⟨la, lb, lc, -⟩ := hB.le
  calc ∑ v ∈ S, (g v : ℝ) * mass2 v ≤ ∑ v ∈ S, 2 * ((primeMultiplicity2 v (a * b * (a + b)) : ℝ) * mass2 v) := by
        refine Finset.sum_le_sum fun v hWitness => ?_
        have h7 : (g v : ℝ) ≤ 2 * (primeMultiplicity2 v (a * b * (a + b)) : ℝ) := by exact_mod_cast hg v hWitness
        nlinarith [hLocalNonneg v]
    _ = 2 * ∑ v ∈ S, (primeMultiplicity2 v (a * b * (a + b)) : ℝ) * mass2 v := by rw [Finset.mul_sum]
    _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
        have := sum_order_mul_mass_le_log_abs_norm h0 S
        nlinarith

theorem exists_stack (hP : IntegralCongruenceApproximation) (hB : BoundedIntegralRepresentation x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ primeMultiplicity2 v (![a, b, a + b] f.eventual_base_mem) = primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + m v ∧
      AdmissibleScale f (m v) (differentOrder v) (y v)) :
    ∃ π : 𝓞 F, π ≠ 0 ∧ logHouse π ≤ 7 * θ ∧ (∀ v ∈ S, primeMultiplicity2 v π = y v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ differentTimesRadical F → π ∈ v.asIdeal ^ j := by
  have hθ := theta_nonneg_of_level_downward_closed hB
  obtain ⟨-, h0⟩ := hB.eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hFieldConstantLe := (ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).1
  choose ϖ hUnifNe hϖ using fun v : HeightOneSpectrum (𝓞 F) => exists_ne_zero_order_eq_one v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : differentTimesRadical F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hLocalNonneg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass2 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have hLogNormNonneg6 : 0 ≤ Real.log (Ideal.absNorm (differentTimesRadical F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * mass2 v + Real.log (Ideal.absNorm (differentTimesRadical F)) = W :=
    ⟨_, rfl⟩
  have hWNonneg28 : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hLocalNonneg v)) hLogNormNonneg6
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨z, hZero, hzLeS, hConjAdapted, hPlaceBound2⟩ := hP F S (fun v => ϖ v ^ y v) (fun v => y v + 1) (differentTimesRadical F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  refine ⟨z, hZero, ?_, fun v hWitness => ?_, hConjAdapted⟩
  ·
    have hcR := (ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).2.1
    have hWDivNonneg : 0 ≤ W / finrank ℚ F := div_nonneg hWNonneg28 hd.le
    have hPlaceBound15 : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * idealApproximationConstant F * Real.exp (W / finrank ℚ F) := fun w => by
      simpa [map_one] using hPlaceBound2 w
    have h1 := log_house_le_log_of_forall_place_le (by nlinarith [Real.one_le_exp hWDivNonneg]) hPlaceBound15
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp] at h1
    have hsum : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * mass2 v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
      have habc := log_abs_norm_span_le_degree_mul_log_house h0
      have hProdBound14 := (ArithmeticCore.NumberFields.CoordDual.log_house_product_and_norm_bounds F (a * b) (a + b)).1
      have hLogTwo3 := (ArithmeticCore.NumberFields.CoordDual.log_house_product_and_norm_bounds F a b).1
      obtain ⟨la, lb, lc, -⟩ := hB.le
      calc ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * mass2 v ≤ ∑ v ∈ S, 2 * ((primeMultiplicity2 v (a * b * (a + b)) : ℝ) * mass2 v) := by
            refine Finset.sum_le_sum fun v hWitness => ?_
            obtain ⟨hmem, hm, -, -, hMean, -⟩ := hS v hWitness
            obtain ⟨-, -, -, -, hJetBound2⟩ := pair_ne_zero_and_log_house_and_order_bounds hB f.eventual_base_mem
            have h3 := three_mul_le_valuation_triple_product hB v
            have h4 : 1 ≤ primeMultiplicity2 v (a * b * (a + b)) := (mem_ideal_pow_iff_le_order v h0 1).1 (by rwa [pow_one])
            have h5 := hJetBound2 v
            have h6 : y v + 1 ≤ 2 * primeMultiplicity2 v (a * b * (a + b)) := by
              rcases le_max_iff.1 hMean with h | h <;> omega
            have h7 : ((y v + 1 : ℕ) : ℝ) ≤ 2 * (primeMultiplicity2 v (a * b * (a + b)) : ℝ) := by exact_mod_cast h6
            nlinarith [hLocalNonneg v]
        _ = 2 * ∑ v ∈ S, (primeMultiplicity2 v (a * b * (a + b)) : ℝ) * mass2 v := by rw [Finset.mul_sum]
        _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
            have := sum_order_mul_mass_le_log_abs_norm h0 S
            nlinarith
    have hLogBound28 := log_abs_norm_le_twice_degree_mul_constant (F := F)
    have hWDivLe : W / finrank ℚ F ≤ 6 * θ + 2 * logRootDiscriminant F := by
      rw [div_le_iff₀ hd, ← hW]
      nlinarith
    have hLogConstantEq : Real.log (idealApproximationConstant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
      unfold idealApproximationConstant
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
        Real.log_pow]
      push_cast
      ring
    have hLogDegNonneg2 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have h6 : Real.log 3 + Real.log 2 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hJetBound2 := hB.le.2.2.2
    unfold taylorJetHeightBound at hJetBound2
    push_cast at hJetBound2
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  ·
    have hc : ϖ v ^ y v ≠ 0 := pow_ne_zero _ (hUnifNe v)
    have ho : primeMultiplicity2 v (ϖ v ^ y v) = y v := by rw [order_pow6 v (hUnifNe v), hϖ v, mul_one]
    have := ne_zero_and_order_eq_of_sub_mem_ideal_pow v hc (by rw [ho]; exact hzLeS v hWitness)
    rw [this.2, ho]

theorem exists_shift_weighted_dist_le (hP : IntegralCongruenceApproximation) (hB : BoundedIntegralRepresentation x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ primeMultiplicity2 v (![a, b, a + b] f.eventual_base_mem) = primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + m v ∧
      AdmissibleScale f (m v) (differentOrder v) (y v)) (hs : f.shift = true) :
    ∃ A : 𝓞 F, ![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem ≠ 0 ∧
      logHouse (![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem) ≤ 8 * θ ∧ logHouse A ≤ 7 * θ ∧
      (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ differentTimesRadical F → A ∈ v.asIdeal ^ j) ∧
      ∀ v ∈ S, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ differentOrder v ∧ 0 < N ∧
          A - z ^ N ∈ v.asIdeal ^ (differentOrder v + 1)) ∧
        primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + 1 ≤ primeMultiplicity2 v (![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem) ∧
        primeMultiplicity2 v (![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem) ≤ primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + differentOrder v + 1 := by
  have hθ := theta_nonneg_of_level_downward_closed hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨hBaseBound14, hPairBound18, hThetaBound15, hTailBound5, -⟩ := pair_ne_zero_and_log_house_and_order_bounds hB f.eventual_base_mem
  rcases S.eq_empty_or_nonempty with hS0 | ⟨v0, hv0Mem2⟩
  · subst hS0
    refine ⟨0, by rwa [zero_mul, sub_zero], by rw [zero_mul, sub_zero]; linarith, by rw [log_house_zero]; linarith,
      fun v _ j _ => Submodule.zero_mem _, fun v hWitness => by simp at hWitness⟩
  have hloc : ∀ v ∈ S, primeMultiplicity2 v (![a, b, a + b] f.eventual_base_mem) = primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) := fun v hWitness => by
    obtain ⟨-, hm, -, -, -, hShiftLift2⟩ := hS v hWitness
    simp only [hs, if_true] at hShiftLift2
    rw [hm, hShiftLift2.1, add_zero]
  have hex : ∀ v ∈ S, ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ differentOrder v ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (differentOrder v + 1)) ∧ ![a, b, a + b] f.eventual_base_mem - c * ![b, a, a] f.eventual_base_mem ≠ 0 ∧
      primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + 1 ≤ primeMultiplicity2 v (![a, b, a + b] f.eventual_base_mem - c * ![b, a, a] f.eventual_base_mem) ∧
      primeMultiplicity2 v (![a, b, a + b] f.eventual_base_mem - c * ![b, a, a] f.eventual_base_mem) ≤ primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + differentOrder v + 1 :=
    fun v hWitness => exists_power_correction_raising_valuation v (differentOrder v) hBaseBound14 hPairBound18 (hloc v hWitness)
  choose! c hLocalApprox hcNeZero hc1 hcBound3 using hex
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hFieldConstantLe := (ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).1
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : differentTimesRadical F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hLocalNonneg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass2 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have hLogNormNonneg6 : 0 ≤ Real.log (Ideal.absNorm (differentTimesRadical F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((differentOrder v + 2 : ℕ) : ℝ) * mass2 v +
      Real.log (Ideal.absNorm (differentTimesRadical F)) = W := ⟨_, rfl⟩
  have hWNonneg28 : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hLocalNonneg v)) hLogNormNonneg6
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨A, -, hAEstimate, hMatrixBound4, hDetNe4⟩ := hP F S c (fun v => differentOrder v + 2) (differentTimesRadical F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  have hValLe29 : ∀ v ∈ S, ![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem ≠ 0 ∧
      primeMultiplicity2 v (![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem) =
        primeMultiplicity2 v (![a, b, a + b] f.eventual_base_mem - c v * ![b, a, a] f.eventual_base_mem) := fun v hWitness => by
    refine ne_zero_and_order_eq_of_sub_mem_ideal_pow v (hcNeZero v hWitness) ?_
    have h1 : -((A - c v) * ![b, a, a] f.eventual_base_mem) ∈ v.asIdeal ^ (differentOrder v + 2 + primeMultiplicity2 v (![b, a, a] f.eventual_base_mem)) := by
      rw [Ideal.neg_mem_iff, pow_add]
      exact Ideal.mul_mem_mul (hAEstimate v hWitness) ((mem_ideal_pow_iff_le_order v hPairBound18 _).2 le_rfl)
    rw [show ![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem - (![a, b, a + b] f.eventual_base_mem - c v * ![b, a, a] f.eventual_base_mem) =
      -((A - c v) * ![b, a, a] f.eventual_base_mem) by ring]
    exact Ideal.pow_le_pow_right (by have := hcBound3 v hWitness; omega) h1
  have hcR := (ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).2.1
  have hWDivNonneg : 0 ≤ W / finrank ℚ F := div_nonneg hWNonneg28 hd.le
  have hPlaceBound15 : ∀ w : InfinitePlace F, w (A : F) ≤ 3 * idealApproximationConstant F * Real.exp (W / finrank ℚ F) := fun w => by
    simpa [map_one] using hDetNe4 w
  have h1 := log_house_le_log_of_forall_place_le (by nlinarith [Real.one_le_exp hWDivNonneg]) hPlaceBound15
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp] at h1
  have hsum := sum_mass_le_twice_triple_height (S := S) hB (g := fun v => differentOrder v + 2) fun v hWitness => by
    have h3 := three_mul_le_valuation_triple_product hB v
    have h4 : 1 ≤ primeMultiplicity2 v (a * b * (a + b)) := (mem_ideal_pow_iff_le_order v h0 1).1 (by rw [pow_one]; exact (hS v hWitness).1)
    omega
  beta_reduce at hsum
  have hLogBound28 := log_abs_norm_le_twice_degree_mul_constant (F := F)
  have hWDivLe : W / finrank ℚ F ≤ 6 * θ + 2 * logRootDiscriminant F := by
    rw [div_le_iff₀ hd, ← hW]
    nlinarith
  have hLogConstantEq : Real.log (idealApproximationConstant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
    unfold idealApproximationConstant
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have hLogDegNonneg2 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h6 : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hJetBound2 := hB.le.2.2.2
  unfold taylorJetHeightBound at hJetBound2
  push_cast at hJetBound2
  have hPoly : logHouse A ≤ 6 * θ + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * logRootDiscriminant F) := by
    linarith
  have hUpper : Real.log 2 + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * logRootDiscriminant F) ≤ θ := by
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  have hLogTwo3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLogThreeNonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨A, (hValLe29 v0 hv0Mem2).1, ?_, by linarith, hMatrixBound4, fun v hWitness => ⟨?_, ?_, ?_⟩⟩
  · have h7 := log_house_sub_le (![a, b, a + b] f.eventual_base_mem) (A * ![b, a, a] f.eventual_base_mem)
    have hMulLe33 := (ArithmeticCore.NumberFields.CoordDual.log_house_product_and_norm_bounds F A (![b, a, a] f.eventual_base_mem)).1
    have hGrowth := max_le_iff.2 (⟨by linarith, by linarith⟩ : logHouse (![a, b, a + b] f.eventual_base_mem) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * logRootDiscriminant F) ∧
      logHouse (A * ![b, a, a] f.eventual_base_mem) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * logRootDiscriminant F))
    linarith
  · obtain ⟨z, N, hN, hAbsNormPos6, hz⟩ := hLocalApprox v hWitness
    refine ⟨z, N, hN, hAbsNormPos6, ?_⟩
    rw [show A - z ^ N = (A - c v) + (c v - z ^ N) by ring]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) (hAEstimate v hWitness)) hz
  · rw [(hValLe29 v hWitness).2]
    exact hc1 v hWitness
  · rw [(hValLe29 v hWitness).2]
    exact hcBound3 v hWitness


theorem exists_bounded_denominator_and_factor (hP : IntegralCongruenceApproximation) (hB : BoundedIntegralRepresentation x θ a b) (hS1 : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal)
    {π L : 𝓞 F} (hπ : π ≠ 0) (hLNe6 : L ≠ 0)
    (hBoundedPi : logHouse π ≤ 7 * θ) (hLogHouseL : logHouse L ≤ 8 * θ)
    (hValLe29 : ∀ v ∈ S, primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + f.k * primeMultiplicity2 v π ≤ primeMultiplicity2 v L) :
    ∃ n E : 𝓞 F, n ≠ 0 ∧ E ≠ 0 ∧ n * L = π ^ f.k * (E * ![b, a, a] f.eventual_base_mem) ∧
      logHouse n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ logHouse E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧
      (∀ v ∈ S, primeMultiplicity2 v n = differentOrder v + 1) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ differentTimesRadical F → n ∈ v.asIdeal ^ j ∧ E ∈ v.asIdeal ^ j := by
  have hθ := theta_nonneg_of_level_downward_closed hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨-, hPairBound18, -, hTailBound5, -⟩ := pair_ne_zero_and_log_house_and_order_bounds hB f.eventual_base_mem
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hFieldConstantLe := (ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).1
  obtain ⟨Q, hQDef⟩ : ∃ Q, π ^ f.k * ![b, a, a] f.eventual_base_mem = Q := ⟨_, rfl⟩
  have hQNonneg : Q ≠ 0 := hQDef ▸ mul_ne_zero (pow_ne_zero _ hπ) hPairBound18
  have hLogQ4 : logHouse Q ≤ (7 * f.k + 1) * θ := by
    have h1 := (ArithmeticCore.NumberFields.CoordDual.log_house_product_and_norm_bounds F (π ^ f.k) (![b, a, a] f.eventual_base_mem)).1
    have h2 := log_house_pow_le3 π f.k
    have h3 : (f.k : ℝ) * logHouse π ≤ f.k * (7 * θ) := mul_le_mul_of_nonneg_left hBoundedPi (by positivity)
    rw [← hQDef]
    nlinarith
  choose ϖ hUnifNe hϖ using fun v : HeightOneSpectrum (𝓞 F) => exists_ne_zero_order_eq_one v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hLocalAux2 : differentTimesRadical F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hQs : Ideal.span {Q} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI : Ideal.span {Q} * differentTimesRadical F ≠ ⊥ := mul_ne_zero hQs hLocalAux2
  have hLocalNonneg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass2 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((differentOrder v + 2 : ℕ) : ℝ) * mass2 v +
      Real.log (Ideal.absNorm (Ideal.span {Q} * differentTimesRadical F)) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) = W := ⟨_, rfl⟩
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨n, hnNonneg, hnS, hOff, hLocalBound12⟩ := hP F S (fun v => ϖ v ^ (differentOrder v + 1)) (fun v => differentOrder v + 2)
    (Ideal.span {Q} * differentTimesRadical F) ((L : F) / Q) (W / finrank ℚ F) hI (by rw [hν, ← hW])
  have hon : ∀ v ∈ S, primeMultiplicity2 v n = differentOrder v + 1 := fun v hWitness => by
    have hc : ϖ v ^ (differentOrder v + 1) ≠ 0 := pow_ne_zero _ (hUnifNe v)
    have ho : primeMultiplicity2 v (ϖ v ^ (differentOrder v + 1)) = differentOrder v + 1 := by rw [order_pow6 v (hUnifNe v), hϖ v, mul_one]
    have := ne_zero_and_order_eq_of_sub_mem_ideal_pow v hc (by rw [ho]; exact hnS v hWitness)
    rw [this.2, ho]
  have hOrderQ : ∀ v, primeMultiplicity2 v Q = f.k * primeMultiplicity2 v π + primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) := fun v => by
    rw [← hQDef, order_mul12 v (pow_ne_zero _ hπ) hPairBound18, order_pow6 v hπ]
  have hnLeQ2 : ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ differentTimesRadical F → n ∈ v.asIdeal ^ (primeMultiplicity2 v Q + j) := fun v hWitness j hj =>
    hOff v hWitness _ (by rw [pow_add]; exact mul_dvd_mul (pow_multiplicity_dvd _ _) hj)
  have hDivEq2 : Q ∣ n * L := dvd_of_forall_order_le hQNonneg (mul_ne_zero hnNonneg hLNe6) fun v => by
    rw [order_mul12 v hnNonneg hLNe6]
    by_cases hWitness : v ∈ S
    · rw [hOrderQ v, hon v hWitness]
      have := hValLe29 v hWitness
      omega
    · have := (mem_ideal_pow_iff_le_order v hnNonneg _).1 (hnLeQ2 v hWitness 0 (by simp))
      omega
  obtain ⟨E, hE⟩ := hDivEq2
  have hENonneg : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero hnNonneg hLNe6 hE
  have hEF : ((E : 𝓞 F) : F) = (n : F) * ((L : F) / Q) := by
    have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hQNonneg
    have := congrArg (fun t : 𝓞 F => (t : F)) hE
    simp only [map_mul] at this
    rw [mul_div_assoc', eq_div_iff hQF]
    linear_combination -this
  have hcR := (ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).2.1
  have hWNonneg28 : 0 ≤ W := by
    rw [← hW]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hLocalNonneg v))
      (Real.log_nonneg ?_)) (Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (Real.posLog_nonneg))
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI)
  have hWDivLe : W / finrank ℚ F ≤ (7 * f.k + 15) * θ + 2 * logRootDiscriminant F := by
    have h1 := sum_mass_le_twice_triple_height (S := S) hB (g := fun v => differentOrder v + 2) fun v hWitness => by
      have h3 := three_mul_le_valuation_triple_product hB v
      have h4 : 1 ≤ primeMultiplicity2 v (a * b * (a + b)) := (mem_ideal_pow_iff_le_order v h0 1).1 (by rw [pow_one]; exact hS1 v hWitness)
      omega
    beta_reduce at h1
    have h2 := posLog_sum_add_log_norm_le (L := L) hQNonneg
    have h3 := log_abs_norm_le_twice_degree_mul_constant (F := F)
    have hNQ : 0 < Ideal.absNorm (Ideal.span {Q}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have hNLe : 0 < Ideal.absNorm (differentTimesRadical F) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h5 : (finrank ℚ F : ℝ) * (logHouse L + logHouse Q) ≤ finrank ℚ F * ((7 * f.k + 9) * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [div_le_iff₀ hd, ← hW, map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  have hWDivNonneg : 0 ≤ W / finrank ℚ F := div_nonneg hWNonneg28 hd.le
  have hAtomCount2 : ∀ w : InfinitePlace F, w (n : F) ≤ 3 * idealApproximationConstant F * Real.exp (W / finrank ℚ F) ∧
      w (E : F) ≤ 3 * idealApproximationConstant F * Real.exp (W / finrank ℚ F) := fun w => by
    have h := hLocalBound12 w
    have hw0 : 0 ≤ w (n : F) := apply_nonneg w _
    have hm1 := le_max_left 1 (w ((L : F) / Q))
    have hHalfBound := le_max_right 1 (w ((L : F) / Q))
    constructor
    · nlinarith
    · rw [hEF, map_mul]
      nlinarith
  have hcR := (ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).2.1
  have hLogConstantEq : Real.log (idealApproximationConstant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
    unfold idealApproximationConstant
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have hLogDegNonneg2 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h6 : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hJetBound2 := hB.le.2.2.2
  unfold taylorJetHeightBound at hJetBound2
  push_cast at hJetBound2
  have hkAux5 : 0 ≤ (f.k : ℝ) * θ := by positivity
  have hB1 : 1 ≤ 3 * idealApproximationConstant F * Real.exp (W / finrank ℚ F) := by nlinarith [Real.one_le_exp hWDivNonneg]
  have hLogThree : Real.log (3 * idealApproximationConstant F * Real.exp (W / finrank ℚ F)) =
      Real.log 3 + Real.log (idealApproximationConstant F) + W / finrank ℚ F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  have hsn := log_house_le_log_of_forall_place_le hB1 fun w => (hAtomCount2 w).1
  have hStepEq2 := log_house_le_log_of_forall_place_le hB1 fun w => (hAtomCount2 w).2
  rw [hLogThree] at hsn hStepEq2
  refine ⟨n, E, hnNonneg, hENonneg, by rw [hE, ← hQDef]; ring, ?_, ?_, hon, fun v hWitness j hj => ⟨?_, ?_⟩⟩
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (hnLeQ2 v hWitness j hj)
  · have h1 := (mem_ideal_pow_iff_le_order v hnNonneg _).1 (hnLeQ2 v hWitness j hj)
    have h2 := congrArg (primeMultiplicity2 v) hE
    rw [order_mul12 v hnNonneg hLNe6, order_mul12 v hQNonneg hENonneg] at h2
    exact (mem_ideal_pow_iff_le_order v hENonneg _).2 (by omega)


theorem exists_left_auxiliary_integers (hR : ConstantTaylorJetClosure) (hT : ZeroDifferentialGivesConstantTwoJet) (hL : LocalPowerCriterionForZeroDifferential) (hP : IntegralCongruenceApproximation) {x : F} {θ : ℝ}
    {a b : 𝓞 F} {r : ℕ} {f : RelationIndex3 r} {S : Finset (HeightOneSpectrum (𝓞 F))} {m y : HeightOneSpectrum (𝓞 F) → ℕ}
    (hB : BoundedIntegralRepresentation x θ a b) (hf : f.isLeft)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ primeMultiplicity2 v (![a, b, a + b] f.eventual_base_mem) = primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + m v ∧
      AdmissibleScale f (m v) (differentOrder v) (y v)) :
    ∃ π A n E L : 𝓞 F, π ≠ 0 ∧ n ≠ 0 ∧ E ≠ 0 ∧ L ≠ 0 ∧
      L = (if f.shift then ![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem else ![a, b, a + b] f.eventual_base_mem) ∧
      (f.shift = false → A = 0) ∧ n * L = π ^ f.k * (E * ![b, a, a] f.eventual_base_mem) ∧
      logHouse π ≤ 7 * θ ∧ logHouse E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧ logHouse n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ logHouse A ≤ 7 * θ ∧
      logHouse L ≤ ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧
      HasConstantTaylorJet 2 (π ^ f.e) ∧ HasConstantTaylorJet 2 E ∧ HasConstantTaylorJet 2 n ∧ HasConstantTaylorJet 2 A ∧
      ∀ v ∈ S, primeMultiplicity2 v π = y v ∧ primeMultiplicity2 v n = differentOrder v + 1 ∧
        (f.shift = true → primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + 1 ≤ primeMultiplicity2 v L ∧
          primeMultiplicity2 v L ≤ primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + differentOrder v + 1) := by
  have hθ := theta_nonneg_of_level_downward_closed hB
  obtain ⟨hBaseBound14, hPairBound18, hThetaBound15, hTailBound5, -⟩ := pair_ne_zero_and_log_house_and_order_bounds hB f.eventual_base_mem
  obtain ⟨π, hπ, hBoundedPi, hPiBound2, hPiLocal⟩ := exists_stack hP hB hS
  obtain ⟨A, hNonneg, hNonvanishing5, hLogHouseL, hcLe3, hFixPair, hvProp⟩ : ∃ A : 𝓞 F, (f.shift = false → A = 0) ∧
      (if f.shift then ![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem else ![a, b, a + b] f.eventual_base_mem) ≠ 0 ∧
      logHouse (if f.shift then ![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem else ![a, b, a + b] f.eventual_base_mem) ≤
        ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧ logHouse A ≤ 7 * θ ∧ HasConstantTaylorJet 2 A ∧
      ∀ v ∈ S, f.shift = true → primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + 1 ≤
          primeMultiplicity2 v (if f.shift then ![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem else ![a, b, a + b] f.eventual_base_mem) ∧
        primeMultiplicity2 v (if f.shift then ![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem else ![a, b, a + b] f.eventual_base_mem) ≤
          primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + differentOrder v + 1 := by
    cases hs : f.shift
    · refine ⟨0, fun _ => rfl, by simpa using hBaseBound14, by simpa using hThetaBound15, by rw [log_house_zero]; linarith,
        by simpa using (hR (𝓞 F) 2).1 0, fun _ _ h => absurd h (by simp)⟩
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := exists_shift_weighted_dist_le hP hB hS hs
      refine ⟨A, fun h => absurd h (by simp), by simpa using h1, by simpa using h2, h3, ?_,
        fun v hWitness _ => by simpa using (h5 v hWitness).2⟩
      refine constant_jet_of_local_power_approx hT hL A fun v e hd _ => ?_
      by_cases hWitness : v ∈ S
      · obtain ⟨z, N, hN, hAbsNormPos6, hz⟩ := (h5 v hWitness).1
        have he := exponent_le_of_dvd_different_radical v e hd
        exact ⟨z, N, Ideal.pow_le_pow_right (by omega) hN, hAbsNormPos6, Ideal.pow_le_pow_right he hz⟩
      · obtain ⟨N, hN, hAbsNormPos6⟩ := exists_pos_nat_mem_pow v (e - 1)
        exact ⟨0, N, hN, hAbsNormPos6, by rw [zero_pow hAbsNormPos6.ne', sub_zero]; exact h4 v hWitness e hd⟩
  have hOrder4 : ∀ v ∈ S, primeMultiplicity2 v (![b, a, a] f.eventual_base_mem) + f.k * primeMultiplicity2 v π ≤
      primeMultiplicity2 v (if f.shift then ![a, b, a + b] f.eventual_base_mem - A * ![b, a, a] f.eventual_base_mem else ![a, b, a + b] f.eventual_base_mem) := by
    intro v hWitness
    obtain ⟨-, hm, -, -, -, hShiftLift2⟩ := hS v hWitness
    rw [hPiBound2 v hWitness]
    cases hs : f.shift
    · simp only [hs, Bool.false_eq_true, if_false] at hShiftLift2 ⊢
      rw [hm]
      generalize f.k * y v = Q at hShiftLift2 ⊢
      omega
    · simp only [hs, if_true] at hShiftLift2
      obtain ⟨-, -, hk, hy⟩ := hShiftLift2
      rw [hk, hy]
      have := (hvProp v hWitness hs).1
      simp only [hs, if_true] at this ⊢
      omega
  have hMulLe33 : ((if f.shift then 8 else 1 : ℕ) : ℝ) ≤ 8 := by split_ifs <;> norm_num
  obtain ⟨n, E, hn, hE, hrel, hCount5, hComm4, on, hOffSet⟩ :=
    exists_bounded_denominator_and_factor hP hB (fun v hWitness => (hS v hWitness).1) hπ hNonvanishing5 hBoundedPi (le_trans hLogHouseL (mul_le_mul_of_nonneg_right hMulLe33 hθ)) hOrder4
  have he1 := e_pos f
  refine ⟨π, A, n, E, _, hπ, hn, hE, hNonvanishing5, rfl, hNonneg, hrel, hBoundedPi, hComm4, hCount5, hcLe3, hLogHouseL, ?_, ?_, ?_, hFixPair,
    fun v hWitness => ⟨hPiBound2 v hWitness, on v hWitness, hvProp v hWitness⟩⟩
  · refine of_mem_all_exact_prime_powers hT hL _ fun v e hd _ => ?_
    by_cases hWitness : v ∈ S
    · have he := exponent_le_of_dvd_different_radical v e hd
      obtain ⟨-, -, -, hLoc5, -⟩ := hS v hWitness
      refine (mem_ideal_pow_iff_le_order v (pow_ne_zero _ hπ) e).2 ?_
      rw [order_pow6 v hπ, hPiBound2 v hWitness]
      omega
    · exact Ideal.pow_mem_of_mem _ (hPiLocal v hWitness e hd) _ he1
  · refine of_mem_all_exact_prime_powers hT hL _ fun v e hd _ => ?_
    by_cases hWitness : v ∈ S
    · have he := exponent_le_of_dvd_different_radical v e hd
      have h1 := hOrder4 v hWitness
      have h2 := congrArg (primeMultiplicity2 v) hrel
      rw [order_mul12 v hn hNonvanishing5, order_mul12 v (pow_ne_zero _ hπ) (mul_ne_zero hE hPairBound18), order_pow6 v hπ,
        order_mul12 v hE hPairBound18, on v hWitness] at h2
      refine (mem_ideal_pow_iff_le_order v hE e).2 ?_
      generalize f.k * primeMultiplicity2 v π = Q at h1 h2
      omega
    · exact (hOffSet v hWitness e hd).2
  · refine of_mem_all_exact_prime_powers hT hL _ fun v e hd _ => ?_
    by_cases hWitness : v ∈ S
    · have he := exponent_le_of_dvd_different_radical v e hd
      refine (mem_ideal_pow_iff_le_order v hn e).2 ?_
      rw [on v hWitness]
      exact he
    · exact (hOffSet v hWitness e hd).1

end FinitePlaceTripleReduction

end ArithmeticCore.Flat.ExplicitAbc
