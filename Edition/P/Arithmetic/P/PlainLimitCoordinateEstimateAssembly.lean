/- Reading edition
Combines centered coordinate estimates, coordinate updates, prime frame properties and
scale moment bounds using explicit inequalities for polynomial error terms.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Setup2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

theorem quadratic_error_le_sq_mul_div_pow (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (hNormNonneg8 : 0 ≤ Y) (hY : Y ≤ J)
    (hIndexJ : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have htPos2 : 0 < t := by linarith
  have hT17Pos : 0 < t ^ 17 := pow_pos htPos2 17
  have hXNonneg : 0 ≤ X := le_trans (by positivity) hX
  have hJNonneg : 0 ≤ J := le_trans (by positivity) hIndexJ
  rw [le_div_iff₀ hT17Pos]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY hNormNonneg8 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hXNonneg]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hXNonneg hXNonneg)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL hXNonneg (hXNonneg.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 hJNonneg

theorem scaled_pow_sum_le_mul_inv_pow_sum (t L : ℝ) (k : ℕ) (hTwentyLe : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have htPos2 : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have hSixT2Le : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have hExpEqPow2 : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hTwentyLe (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

theorem exists_frobeniusData_of_ingredients : FrobeniusDataOfScaleEstimates := by
  intro hAdmissible hL2 hC fibreInterpInt hK A d n W 𝔖 h𝔖 hc
  have hB := W.special_linear
  have hTwentyLe : (20 : ℝ) ≤ W.t := by
    have h := hB.t_lower_bound.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ Real.log W.J
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.t_pow_le_j
  have hTPowLeJ : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.twenty_le_b; omega)).trans tb
  have hJPos : 0 < W.J := by have := hB.powerBound3; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.powerBound3; linarith
  have hJ361Sq : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) hTwentyLe 4
    have := hTPowLeJ 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hT2Le2J : W.t ^ 2 ≤ 2 * W.J := by have := hTPowLeJ 2 (by norm_num); linarith
  have hT3LeJ : W.t ^ 3 ≤ W.J := hTPowLeJ 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y W.integerStepBound ∧ d.D y ≤ (1 + W.sqrtSlack) * ((j : ℕ) + 1) * ackermannBound2 W.J W.Λ * z + W.certificateErrorBound ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * primeDivisors W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ primeInterval W.J, P ∉ B → ∃ E, ModApprox ((P : ℕ) ^ n) (fun _ : Unit => PrimeCoordinates.centeredCoord z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.restrictValue P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.approxErrorBound) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := hL2 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := hL2 W j (W.t ^ 2) le_rfl hT2Le2J
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hBounds5 using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with hBSpec
  have hBallCard : (Ball.card : ℝ) ≤ (primeDivisors W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * primeDivisors W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hBounds5 z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hT3InvCancel : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have hInvPowNonneg : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) hInvPowNonneg
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [hT3InvCancel]
    have hnCardLe : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right hnCardLe (by positivity)
    have hP0 : (0 : ℝ) ≤ primeDivisors W.J := Nat.cast_nonneg _
    have hExpEqPow2 := mul_le_mul_of_nonneg_right e1 hP0
    have hJ5Nonneg : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * primeDivisors W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (primeDivisors W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, hAdmSpec⟩ := hAdmissible W.J hJ361Sq Ball hBallCard
  have hsub : ∀ P ∈ primeInterval W.J \ Ball, P ∈ primeInterval W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((ceilLogPow W.b W.J : ℝ≥0) : ℝ) = ((ceilLogPow W.b W.J : ℕ) : ℝ) := NNReal.coe_natCast _
  have hPowLeCeil : W.t ^ W.b ≤ ((ceilLogPow W.b W.J : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primeInterval W.J \ Ball
    pmin := ⌈W.J ^ 10⌉₊
    logP2 := 11 * W.t
    hP := fun P hP => ⟨(hAdmSpec P (hsub P hP)).2.2.1, (hAdmSpec P (hsub P hP)).2.2.2⟩
    lam := (ceilLogPow W.b W.J : ℝ≥0)
    κ := ackermannBound2 W.J W.Λ
    κ₁ := linearBudget W.J W.Λ
    κ' := CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ
    kappa_nonneg3 := le_trans (by positivity) hKW.1
    firstStandardForm := W.gramScale
    ζ := W.ζ
    ζ' := W.ζ'
    scheme_tensor_admissible := fun P hP => (fibreInterpInt W P (hsub P hP)).1
    unit := by
      intro P hP
      exact (fibreInterpInt W P (hsub P hP)).2.2.2
    exact := fun P hP => (fibreInterpInt W P (hsub P hP)).2.1
    controlled_approx_of_same_point := by
      intro P hP
      exact (fibreInterpInt W P (hsub P hP)).2.2.1
    scaled_bound := W.updateWeightBound
    covers4 := by
      intro P hP
      exact (hC W).1 P (hsub P hP)
    sizes := 𝔖
    sizes_nonneg := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    step_le := W.integerStepBound
    hL := W.sqrtSlack
    bounds_spec := W.certificateErrorBound
    eL := W.approxErrorBound
    scale25 := W.J⁻¹ ^ 4
    lift := y
    lift_spec3 := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := hBounds5 z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun hMem => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hMem⟩⟩
    depth5 := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    Db := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    inv_sq_pos := pow_pos (inv_pos.2 hJPos) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { card := hcard
      joinShiftedUnit := fun P hP => ⟨(hAdmSpec P (hsub P hP)).1, (hAdmSpec P (hsub P hP)).2.1⟩
      pmin := Nat.le_ceil _
      logP2 := rfl
      c₀ := hB.t_lower_bound.2.2
      lam := ?_
      ackermannBound2 := ?_
      firstStandardForm := ?_
      scaled_bound := ?_
      step_le := Nat.floor_le (pow_nonneg t0 _)
      hL := rfl
      bounds_spec := ?_
      eL := ?_
      scale25 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      depth5 := rfl
      Db := rfl
      η := rfl }
  · show ((ceilLogPow W.b W.J : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
    rfl
  · show ((ceilLogPow W.b W.J : ℝ≥0) : ℝ) ^ 2 / 3 ≤ ackermannBound2 W.J W.Λ ∧ ackermannBound2 W.J W.Λ ≤ CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ ∧
      CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * ackermannBound2 W.J W.Λ ∧
      CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ ≤ 2 / 5 * ((ceilLogPow W.b W.J : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.gramScale ∧ W.gramScale ≤ √(2 * n) * ((ceilLogPow W.b W.J : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold Setup2.gramScale etaOfScale
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * (Real.log W.J)⁻¹ ^ 2 * ((ceilLogPow W.b W.J : ℕ) : ℝ) =
      √(2 * n) * ((ceilLogPow W.b W.J : ℕ) : ℝ) / Real.log W.J ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.updateWeightBound k s ∧ W.updateWeightBound k s ≤ n * ((ceilLogPow W.b W.J : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (hC W).2 k s hk hs0 hs
  · show 0 ≤ W.certificateErrorBound ∧ W.certificateErrorBound ≤ ((ceilLogPow W.b W.J : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.certificateErrorBound = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold Setup2.certificateErrorBound
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have hTwentyPowLe : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.twenty_le_b; omega)
      have hT19Nonneg := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right hTwentyLe hT19Nonneg
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := hTwentyPowLe
    have hEightT31LeJ : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := hTPowLeJ 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right hTwentyLe h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact quadratic_error_le_sq_mul_div_pow W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.t_pow_c_le hEightT31LeJ c0 hB.t_lower_bound.2.2 hPowLeCeil
  · show W.approxErrorBound ≤ ((ceilLogPow W.b W.J : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold Setup2.approxErrorBound
    have hFiveLeB : 5 ≤ W.b := by have := hB.twenty_le_b; omega
    refine scaled_pow_sum_le_mul_inv_pow_sum W.t _ (W.b - 5) hTwentyLe (by have := hB.twenty_le_b; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hFiveLeB]
    exact hPowLeCeil

end ArithmeticCore.E.Setup2
